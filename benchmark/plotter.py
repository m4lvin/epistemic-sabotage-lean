import os
import json
import matplotlib.pyplot as plt

class MakePlot:
  def __init__(self,g_data:list['float'], h_data:list['float'], file_name:str, plt_title:tuple[str,str]) -> None:
    self.g_data = g_data
    self.h_data = h_data
    self.file_name = file_name
    self.plt_title = plt_title


  def build_plot_element(self, title:str):
    plt.plot(self.g_data,color = 'red', linestyle='dashed', label="G Model Checking")
    plt.plot(self.h_data, color = 'blue', linestyle='-.', label = "H Model Checking")
    plt.legend()
    plt.grid(True, linestyle=':', alpha=0.3)
    plt.xlabel('Formula depth(n)')
    plt.ylabel('Execution time')
    plt.title(title)

  def make_plot(self, switch:bool):
    # switch = True implies image will be saved, otherwise image will be drawn on the screen
    plt.rcParams.update({
      "text.usetex": True,
      "text.latex.preamble": r"\usepackage{amssymb}"  # Required for \lozenge and \blacksquare
      })
    plt.clf()
    self.build_plot_element(self.plt_title[0])
    try:
      # Force Matplotlib to draw the plot right now.
      # This will trigger the LaTeX compiler and catch any syntax errors.
      plt.gcf().canvas.draw()
    except Exception as e:
      print(f"There has been an error: {e}")
      print("Reverting to plain text...")
      # Disable usetex for the fallback.
      plt.clf()
      plt.rcParams.update({"text.usetex": False})
      self.build_plot_element(self.plt_title[1])


    if switch :
      plt.savefig(self.file_name, dpi=400, bbox_inches='tight'); print(f"Done creating {self.file_name}.")
    else:
      plt.show()

def main(json_path, plt_title:tuple[str, str], plt_show_or_savefig:bool):
  data = {}
  with open(json_path, 'r') as f:
    data = json.load(f)
  graph_data = data['benchmark-data']['graph']
  history_data = data['benchmark-data']['history']
  pltr = MakePlot(graph_data, history_data, f"{json_path[:-5]}.png", plt_title)
  pltr.make_plot(plt_show_or_savefig)

if __name__ == "__main__":
  plot_titles= [(r"$K \blacksquare \lozenge^n \lozenge \top \rightarrow \blacksquare K \lozenge^n \lozenge \top$", "K [D]<>^n <>T -> [D]K<>^n<>T"),
                (r"$K\blacklozenge\lozenge^n \lozenge\top \land \blacksquare\neg K\lozenge^n \lozenge\top$", "K<D><>^n<>T & [D]~K <>^n<>T"),
                (r"$\blacklozenge(K \lozenge \blacklozenge^n \square \bot \rightarrow \lozenge K \blacklozenge^n \square \bot)$","<D>(K<>(<D>)^n[]F -> <>K(<D>)^n[]F)"),
                (r"$\blacklozenge\blacklozenge\lozenge^n K \blacklozenge\square\bot$", "<D><D>(<>)^n K<D>[]F")
                ]
  for i in [0,1,2,3]:
    main(f"benchmark-data-bench-ex-{i+1}.json", plot_titles[i], True)
