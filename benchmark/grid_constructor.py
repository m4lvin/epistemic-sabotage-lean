from make_examples import create_nodes_and_links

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

  def make_grid_txt(self):
    file_content = create_nodes_and_links(self.make_grid_dict)
    file_content = file_content + '0' +"\n" + "\nQUERY\n" + "<><D>"*(self.n-1)+"<>"*(self.m-1)+ "K t"
    with open(self.file_path, 'w') as f:
      f.write(file_content)

if __name__ == '__main__':

  N = 6
  for i in range(2, N+1):
    file_path = f"../input-examples/grid/grid-{i-2}.txt"
    grd  = Grid(i, i, file_path)
    grd.make_grid_txt()
