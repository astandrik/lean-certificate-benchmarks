"""Plot the six block-level savings and the prespecified intervals."""

import argparse
import json
import math
from pathlib import Path

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.lines import Line2D
from matplotlib.patches import Patch


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("summary", type=Path)
    parser.add_argument("output_stem", type=Path)
    args = parser.parse_args()
    data = json.loads(args.summary.read_bytes())
    plt.rcParams.update({"font.family":"DejaVu Sans","font.size":9,"svg.fonttype":"none"})
    fig,ax = plt.subplots(figsize=(6.8,1.88))
    fig.subplots_adjust(left=.18, right=.985, bottom=.32, top=.75)
    teal, ink = "#247084", "#182c32"
    ax.axvspan(-5,5,color="#eceff0",zorder=0)
    ax.axvline(0,color="#7b888c",linewidth=.75)
    ax.axvline(5,color="#78898c",linewidth=.7,linestyle=(0,(3,3)))
    all_x = [-5,5]
    for y,case in ((1,"primary"),(0,"heldout")):
        rec=data[case]
        xs=[r["saving"] for r in rec["rows"]]
        ys=[y+d for d in (.02,.10,.18,.06,.14,.22)]
        for x,y_point,row in zip(xs,ys,rec["rows"]):
            marker="o" if row["order"]=="ABBA" else "^"
            ax.scatter(x,y_point,marker=marker,s=24,facecolors="white",edgecolors=teal,linewidths=1.1,zorder=3)
        lo,hi=rec["ci95"]
        ax.plot([lo,hi],[y-.16,y-.16],color=ink,linewidth=1.6,solid_capstyle="butt")
        ax.plot([lo,hi],[y-.16,y-.16],"|",color=ink,markersize=7,markeredgewidth=1.1)
        ax.scatter(rec["savings_mean"],y-.16,marker="D",s=25,color=ink,zorder=4)
        all_x.extend(xs+[lo,hi])
    lower=5*math.floor(min(all_x)/5)
    upper=5*math.ceil(max(all_x)/5)
    ax.set_xlim(lower-.65,upper+.65)
    ax.set_ylim(-.48,1.52)
    ax.set_yticks([1,0],labels=["4127 · 68 proofs","2683 · 91 proofs"])
    ax.set_xticks(range(lower,upper+1,5))
    ax.tick_params(axis="both",length=0,labelsize=8,colors=ink,pad=4)
    ax.set_xlabel("Full-build time saved with fewer modules (%)",fontsize=9,labelpad=5)
    ax.spines[["left","right","top"]].set_visible(False)
    ax.spines["bottom"].set_color("#bac4c6")
    handles=[Line2D([],[],marker="o",mec=teal,mfc="white",linestyle="None",markersize=5,label="ABBA"),
             Line2D([],[],marker="^",mec=teal,mfc="white",linestyle="None",markersize=5,label="BAAB"),
             Line2D([],[],color=ink,marker="D",markersize=4,linewidth=1.5,label="Mean and 95% interval"),
             Patch(facecolor="#eceff0",edgecolor="#bac4c6",linewidth=.5,label="±5% practical band")]
    fig.legend(handles=handles,ncol=4,loc="upper center",bbox_to_anchor=(.54,.99),frameon=False,
               fontsize=8,handlelength=1.5,columnspacing=1.3)
    args.output_stem.parent.mkdir(parents=True,exist_ok=True)
    fig.savefig(args.output_stem.with_suffix(".png"),dpi=300,facecolor="white")
    fig.savefig(args.output_stem.with_suffix(".svg"),facecolor="white",metadata={"Date":None})
    plt.close(fig)


if __name__=="__main__":
    main()
