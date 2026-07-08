from make_examples import create_nodes_and_links

def make_grid(n:int, m:int):
  links = map(lambda x: f"{x[0]}->{x[1]}", [(i, i+m) for j in range(0, (n-1)*m, m) for i in range(j, j+m)] + [(j, j+1) for i in range(0,n*m, m) for j in range(i, i+m-1 )])
  nds = list(map(str, list(range(n*m))))
  nds[n*m-1]= f"{n*m-1}:t"
  return {'nodes':nds, 'links': list(links)}

def main(N:int, M:int, file_path):
  file_content = create_nodes_and_links(make_grid, N, M)
  file_content = file_content + '0' +"\n" + "\nQUERY\n" + "<><D>"*(N-1)+"<>"*(M-1)+ "K t"
  with open(file_path, 'w') as f:
    f.write(file_content)


if __name__ == '__main__':
  # N by M grid
  N = 3
  M = 3
  file_path = "../input-examples/grid.txt"

  main(N, M, file_path)
