import os
import random
from functools import reduce
from collections import deque

def create_nodes_and_links(create_graph, *args, **kwargs):
  graph = create_graph(*args, **kwargs)
  file_content = "NODES\n"
  file_content = reduce(lambda x,y: x+y+"\n", graph["nodes"], file_content)
  file_content = file_content + "\nLINKS\n"
  file_content = reduce(lambda x,y: x+y+"\n", graph["links"], file_content)
  file_content = file_content+ "\nSTART\n"

  return file_content


class Random_Graph:
  def __init__(self, n, ld, path, form, form_iter, depth=40) -> None:
    self.num_nodes = n
    self.link_density = ld
    self.path = path
    self.form_type = form
    self.form_iter = form_iter
    self.depth = depth
  def make_random_graph_dict(self) -> dict:
    links = map(lambda x: f"{x[0]}->{x[1]}" ,random.sample(list(filter(lambda x: not (x[0]== x[1]), [(x,y) for y in range(self.num_nodes) for x in range(self.num_nodes)])), round(self.link_density * self.num_nodes*(self.num_nodes-1))))
    return {"nodes": map(str, list(range(self.num_nodes))), "links": links}

  def make_random_graph_json(self):
    file_content = create_nodes_and_links(self.make_random_graph_dict)
    for deep in range(self.depth):
      file_contents = file_content + str(random.randint(0, self.num_nodes-1)) +"\n" + "\nQUERY"
      file_path = self.path+f"/ex-{deep}.txt"
      with open(file_path, "w") as f:
        f.write(file_contents+"\n"+self.form_type.format(iter = self.form_iter * deep)+"\n")

class Grid:
  def __init__(self, n:int ,m:int, file_path) -> None:
    # n by m grid
    if n>1 and m>1 :
      self.n = n
      self.m = m
      self.file_path = file_path
    else:
      raise Exception("Sides must be greater than equal to 2")

  def make_grid_dict(self):
    links = map(lambda x: f"{x[0]}->{x[1]}", [(i, i + self.m) for j in range(0, (self.n-1)*self.m, self.m) for i in range(j, j + self.m)] + [(j, j+1) for i in range(0, self.n * self.m, self.m) for j in range(i, i+self.m-1 )])
    nds = list(map(str, list(range(self.n * self.m))))
    nds[self.n * self.m-1]= f"{self.n * self.m-1}:t"
    return {'nodes':nds, 'links': list(links)}

  def make_grid_json(self):
    file_content = create_nodes_and_links(self.make_grid_dict)
    file_content = file_content + '0' +"\n" + "\nQUERY\n" + "<><D>"*(self.n-1)+"<>"*(self.m-1)+ "K t"
    with open(self.file_path, 'w') as f:
      f.write(file_content)


class Line_Trans_Cl:
  def __init__(self, num_nodes:int, file_name:str) -> None:
    if num_nodes > 3:
      self.num_nodes = num_nodes
      self.file_name = file_name
    else:
      raise Exception("Number of nodes should be more than equal to 4.")


  def make_graph_dict(self):
    nds = [str(x )for x in range(self.num_nodes)]
    nds[self.num_nodes-1] = f"{self.num_nodes-1}:t"
    links = [f"{i}->{j}" for i in range(self.num_nodes-1) for j in range(i+1, self.num_nodes)]
    return {"nodes": nds, "links":links}

  def make_gaph_json(self):
    file_content = create_nodes_and_links(self.make_graph_dict)
    file_content = file_content + '0' +"\n" + "\nQUERY\n" + "<><D>"*((self.num_nodes)//3)+"<>"*(((self.num_nodes)*2)//3)+ "K t"
    with open(self.file_name, 'w') as f:
      f.write(file_content)


def random_graph_init():
  # K[D]<>^*<>T -> [D]K <>^*<>T
  # K<D><>^*<>T & [D]~K <>^*<>T
  # <D>(K<>(<D>)^*[]F -> <>K(<D>)^*[]F)
  # <D><D>(<>)^*K<D>[]F

  #Observation : having <D>K<> as an iterator in the formula is bad for the model checker. Even (<D><>)^* slows down miserably. Nested K is bad.

  N = 2 # we focus only at the first two types of formula only. For which we produce two random graphs. For each random graph we have 40 instance of it with increasing formula depth
  if not reduce(lambda x,y: x and y, [os.path.exists(f'../input-examples/bench-ex-{i+1}') for i in range (N)], True):
    for i in range(N) : os.mkdir(f'../input-examples/bench-ex-{i+1}')

  random_graph_paths = [os.path.abspath(os.path.expanduser(f"../input-examples/bench-ex-{i+1}")) for i in range(N)]
  print("The random graphs can be found int he following folders:\n"+ reduce(lambda x, y: x+'\n'+y, random_graph_paths))

  form_synt = {"formula-types":("(K[D]{iter}<>T -> [D]K{iter}<>T)", "(K<D>{iter}<>T & [D]~K {iter}<>T)", "<D>(K<>{iter}[]F -> <>K{iter}[]F)", "<D><D>{iter}K<D>[]F" ), "iter" : ("<>", "<>",  "<D>", "<>")}
  num_node_list = (17, 21, 6, 10)
  density_list = (0.2, 0.2, 0.34, 0.2)

  for i in range(N):
    r_ob = Random_Graph(num_node_list[i], density_list[i],random_graph_paths[i], form_synt["formula-types"][i], form_synt["iter"][i])
    r_ob.make_random_graph_json()

def line_trans_cl_init():
  S = 4
  N = 44 #there are intotal 40 instances of a line graph with transtisitive closure. line-trans-cl-{i-4}.txt
  if not os.path.exists("../input-examples/line-trans-cl"):
    os.mkdir("../input-examples/line-trans-cl")

  print("The line graphs can be found in:\n ../input-example/line-trans-cl")
  for i in range(S, N):
    file_name = f"../input-examples/line-trans-cl/line-trans-cl-{i-4}.txt"
    ltrcl = Line_Trans_Cl(i, file_name)
    ltrcl.make_gaph_json()

def grid_init():
  if not os.path.exists("../input-examples/grid"):
    os.mkdir("../input-examples/grid")

  print("The grid graphs can be found in:\n ../input-example/grid")

  N = 6
  for i in range(2, N+1):
    file_path = f"../input-examples/grid/grid-{i-2}.txt"
    grd  = Grid(i, i, file_path)
    grd.make_grid_json()


def main():
  ans = input("Do you want to create the random graphs?(y/n)")
  ans = ans.lower()

  if ans  == 'y' :
    print("creating the random graphs")
    random_graph_init()
  else:
    print("skipped random graph")

  ans = input("Do you want to create the transitively closed line graphs?(y/n)")
  ans = ans.lower()

  if ans  == 'y' :
    print("creating the line graphs")
    line_trans_cl_init()
  else:
    print("skipped line graph")

  ans = input("Do you want to create the grid graphs?(y/n)")
  ans = ans.lower()

  if ans  == 'y' :
    print("creating the grid graphs")
    grid_init()
  else:
    print("skipped line graph")

if __name__ == "__main__":
  main()
