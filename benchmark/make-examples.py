import os
import random
from functools import reduce

def create_random_graph(num_nodes, link_density=0.4):
  links = map(lambda x: f"{x[0]}->{x[1]}" ,random.sample(list(filter(lambda x: not (x[0]== x[1]), [(x,y) for y in range(num_nodes) for x in range(num_nodes)])), round(link_density * num_nodes*(num_nodes-1))))
  return {"nodes": map(str, list(range(num_nodes))), "links": links}


def main(num_nodes, path, formula:str, form_iter:str, depth = 50):
  graph = create_random_graph(num_nodes)
  file_content = "NODES\n"
  file_content = reduce(lambda x,y: x+y+"\n", graph["nodes"], file_content)
  file_content = file_content + "\nLINKS\n"
  file_content = reduce(lambda x,y: x+y+"\n", graph["links"], file_content)
  # str(random.randint(0, num_nodes)) uncomment it to randomise the starting position
  file_content = file_content+ "\nSTART\n"+ "7\n" + "\nQUERY"
  for deep in range(depth):
    file_path = path+f"/ex-{deep}.txt"
    with open(file_path, "w") as f:
      f.write(file_content+"\n"+formula.format(iter = form_iter*deep)+"\n")


if __name__ == "__main__":
  # K[D]\phi -> [D]K \phi
  # K<D>\phi & [D]~K \phi
  # K<>\phi -> <>K \phi
  # K \phi^{\le n} -> k<D> \phi^{\le n-1}, \phi^{\le }:= []F || ||_{1\le i \le n}<D>^i [] F
  form_synt = {"formula-types":("(K[D]{iter}<>T -> [D]K{iter}<>T)", "(K<D>{iter}<>T & [D]~K {iter}<>T)", "(K<>{iter}[]F -> <>K{iter}[]F)", "{iter}[]F" ), "iter" : "<D>K<>"}
  num_node_list = (15, 20, 25, 30)
  for i in range(4):
    path = os.path.abspath(os.path.expanduser(f"../input-examples/bench-ex-{i+1}"))
    main( num_node_list[i],path, form_synt["formula-types"][i], form_synt["iter"])
