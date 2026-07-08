import os
import random
from functools import reduce
from collections import deque

def create_random_graph(num_nodes, link_density=0.4):

  links = map(lambda x: f"{x[0]}->{x[1]}" ,random.sample(list(filter(lambda x: not (x[0]== x[1]), [(x,y) for y in range(num_nodes) for x in range(num_nodes)])), round(link_density * num_nodes*(num_nodes-1))))
  return {"nodes": map(str, list(range(num_nodes))), "links": links}


def create_nodes_and_links(create_graph, *args, **kwargs):
  graph = create_graph(*args, **kwargs)
  file_content = "NODES\n"
  file_content = reduce(lambda x,y: x+y+"\n", graph["nodes"], file_content)
  file_content = file_content + "\nLINKS\n"
  file_content = reduce(lambda x,y: x+y+"\n", graph["links"], file_content)
  file_content = file_content+ "\nSTART\n"

  return file_content


def main(num_nodes, link_dnsity, path, formula:str, form_iter:str, depth = 40):
  file_content = create_nodes_and_links(create_random_graph, num_nodes = num_nodes, link_density = link_dnsity)
  for deep in range(depth):
    file_contents = file_content + str(random.randint(0, num_nodes-1)) +"\n" + "\nQUERY"
    file_path = path+f"/ex-{deep}.txt"
    with open(file_path, "w") as f:
      f.write(file_contents+"\n"+formula.format(iter = form_iter*deep)+"\n")





if __name__ == "__main__":
  # K[D]<>^*<>T -> [D]K <>^*<>T
  # K<D><>^*<>T & [D]~K <>^*<>T
  # <D>(K<>(<D>)^*[]F -> <>K(<D>)^*[]F)
  # <D><D>(<>)^*K<D>[]F

  #Observation : having <D>K<> as an iterator in the formula is bad for the model checker. Even (<D><>)^* slows down miserably. Nested K is bad.

  form_synt = {"formula-types":("(K[D]{iter}<>T -> [D]K{iter}<>T)", "(K<D>{iter}<>T & [D]~K {iter}<>T)", "<D>(K<>{iter}[]F -> <>K{iter}[]F)", "<D><D>{iter}K<D>[]F" ), "iter" : ("<>", "<>",  "<D>", "<>")}
  num_node_list = (17, 21, 6, 10)
  density_list = (0.2, 0.2, 0.34, 0.2)
  for i in range(4)[3:]:
    path = os.path.abspath(os.path.expanduser(f"../input-examples/bench-ex-{i+1}")) #
    #  deque(map(lambda x: os.remove(f"{path}/{x}"), os.listdir(path)), maxlen=0) # to clear the bench-ex-i folders.
    main( num_node_list[i], density_list[i], path, form_synt["formula-types"][i], form_synt["iter"][i])
