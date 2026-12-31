"""Generate the manuscript figure from sweep.csv, using exact fractions before plotting."""
import csv
from fractions import Fraction
from pathlib import Path
import matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt
plt.rcParams.update({'font.family':'serif','font.size':9,'axes.spines.top':False,'axes.spines.right':False,'pdf.fonttype':42})
here=Path(__file__).parent
records=list(csv.DictReader(open(here/'sweep.csv')))
models=['baseline','positive_margin','disturbed_3d','general_diagonal']
names=['Baseline','Positive margin','Disturbed 3-state','General diagonal']
colors=['#545454','#0066A1','#A44B00','#26734D']
markers=['o','s','^','D']
fig,ax=plt.subplots(1,2,figsize=(8.4,3.35),layout='constrained')
for i,(model,name,col,marker) in enumerate(zip(models,names,colors,markers)):
    rows=[r for r in records if r['model']==model]
    # baseline and positive margin counts coincide: plot only once.
    if model!='positive_margin':
        label='Baseline / positive margin' if model=='baseline' else name
        ax[0].plot([int(r['bits']) for r in rows],[int(r['boxes']) for r in rows],marker=marker,color=col,label=label,lw=1.3,ms=6 if i==0 else 3.5,mfc='white' if i==0 else col)
        ax[0].plot([int(r['bits']) for r in rows],[int(r['candidates']) for r in rows],marker=marker,color=col,linestyle='--',lw=1.2,ms=6 if i==0 else 3.5,mfc='white' if i==0 else col)
    finite=[r for r in rows if r['digital'] and r['real']]
    if finite:
        ax[1].plot([int(r['bits']) for r in finite],[float(Fraction(r['digital'])-Fraction(r['real'])) for r in finite],color=col,marker=marker,label=name,lw=1.3,ms=4)
ax[0].set_yscale('log');ax[0].set_xlabel('Common fractional bits');ax[0].set_ylabel('Number of boxes / candidates')
ax[0].set_title('(a) Maximal boxes and candidates',loc='left',fontweight='bold',fontsize=10)
ax[0].legend(loc='upper left',fontsize=7.6,frameon=False)
ax[1].set_yscale('symlog',linthresh=2**-26);ax[1].set_xlabel('Common fractional bits');ax[1].set_ylabel('Digital minus real resource')
ax[1].set_title('(b) Exact budget gap',loc='left',fontweight='bold',fontsize=10)
ax[1].legend(loc='upper right',fontsize=7.6,frameon=False)
for a in ax:
 a.set_xticks([2,4,8,12,16,20,24]); a.grid(axis='y',alpha=.25,linewidth=.4)
out=here.parent/'figures'/'Figure_1.pdf';out.parent.mkdir(exist_ok=True)
fig.savefig(out,bbox_inches='tight',metadata={'CreationDate':None,'ModDate':None})
