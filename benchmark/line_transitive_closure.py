from make_examples import create_nodes_and_links

def make_line_trans(n:int):
  nds = [str(x )for x in range(n)]
  nds[n-1] = f"{n-1}:t"
  links = [f"{i}->{j}" for i in range(n-1) for j in range(i+1, n)]

  return {"nodes": nds, "links":links}

def main(num_nodes:int, file_name:str):
  file_content = create_nodes_and_links(make_line_trans, num_nodes)
  file_content = file_content + '0' +"\n" + "\nQUERY\n" + "<><D>"*((num_nodes)//3)+"<>"*(((num_nodes)*2)//3)+ "K t"
  with open(file_name, 'w') as f:
    f.write(file_content)


if __name__ == '__main__':
  n = 4
  file_name = "../input-examples/line-trans-cl.txt"
  main(n, file_name)
