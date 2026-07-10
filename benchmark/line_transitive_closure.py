from make_examples import create_nodes_and_links
from functools import reduce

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



if __name__ == '__main__':
  n = 44
  for i in range(4, n):
    file_name = f"../input-examples/line-trans-cl/line-trans-cl-{i-4}.txt"
    ltrcl = Line_Trans_Cl(i, file_name)
    ltrcl.make_gaph_json()
