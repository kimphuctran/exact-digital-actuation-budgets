# Exacte budgetten voor digitale aansturing (EDAB)

[English](README.md) · [Français](README.fr.md) · **Nederlands** · [Tiếng Việt](README.vi.md)

Kim Phuc Tran. *Exact digital actuation budgets and minimum command precision for robust control*.

1. Univ. Lille, ENSAIT, ULR 2461 – GEMTEX – Génie et Matériaux Textiles, F-59000 Lille, France
2. International Chair in Data Science and Explainable Artificial Intelligence, International Research Institute for Artificial Intelligence and Digital Transformation (IAD), Dong A University, 33 Xo Viet Nghe Tinh Street, Hoa Cuong Ward, Da Nang, Vietnam

## Artikel en bewijzen · R4

[Volledige tekst](publication/dist/EDAB_Automatica_R4_Manuscript.pdf) · [LaTeX](publication/dist/EDAB_Automatica_R4_Source.zip) · [S1 · Code en gegevens](publication/dist/EDAB_Automatica_R4_S1.zip) · [S2 · Lean-bewijzen](publication/dist/EDAB_Automatica_R4_S2.zip) · [Alle bestanden](publication/dist/EDAB_Automatica_R4_Package.zip)

De acht Lean-bestanden bevatten 135 gecontroleerde declaraties. De gids koppelt ze aan de elf resultaten en de vier voorbeelden. Met S1 zijn de numerieke vergelijkingen afzonderlijk te herhalen.

[Gids bij de bewijzen](formal/README.md) · [Lean-verslag](publication/Lean_report.txt) · [Numerieke controles](publication/Numerical_report.txt)

## Reproduceerbaar onderzoek

De [handleiding](reproduction/README.md) behandelt 480 systemen voor alle toegelaten breedtes en 305 beslissingen bij vaste waarnemingen. Bij 16 fractionele bits per waarnemingsgrens vereist het basismodel 18 fractionele bits per stuurkanaal. De oplosser laat alle diagonale waarden van de toestandsmatrix toe en optimaliseert de precisie met of zonder bovengrenzen per kanaal. Het dashboard en de resultatenmap hieronder beschrijven de drie oorspronkelijke modellen.

    sh reproduction/reproduce.sh --no-plot

[Python API](edab/precision.py) · [CSV](reproduction/sweep.csv) · [JSON](reproduction/cross_check.json)


EDAB berekent exact het minimale gedeelde budget voor het ongunstigste informatieblok. Het gekoppelde lineaire model heeft rationale coëfficiënten, diagonale ingangsversterkingen en acties op een eindig rooster. De stapgroottes voor toestanden en acties zijn onafhankelijk. Restklassen beperken de berekening tot extreme vertegenwoordigers. Een rij zonder toelaatbare actie bewijst dat ook een hoger budget niet volstaat.

Afzonderlijk onderzoek naar continue regeling · [exact-actuation-budgets](https://github.com/kimphuctran/exact-actuation-budgets).

## Resultatendashboard

Download of kloon de repository en open het [dashboard](docs/results-dashboard.html) in een browser. Het werkt offline. Kies **Nederlands** in het menu bovenaan.

![Resultatendashboard](docs/images/interface.webp)

Exacte referentieberekeningen met rationale getallen. Een ontbrekend digitaal budget duidt op onhaalbaarheid door een lege rij. De voorbeelden met drie toestanden en met een positieve marge vergelijken kandidaten uit restklassen met de volledige verzameling maximale blokken.

## Resultaten reproduceren

Gebruik Python 3.10 of hoger vanuit de hoofdmap. Voor de berekeningen, tests en experimenten volstaat de standaardbibliotheek.

```bash
python -m unittest discover -s tests -v
python run_experiments.py
python verify_study.py
python -m edab examples/original.json --state-bits 16 --action-bits 16
python -m edab examples/positive_margin.json --state-bits 16 --action-bits 16
```

De grafiek opnieuw maken

```bash
python -m pip install matplotlib numpy
python docs/plot_resolution.py
```

[Oplosser](edab/certify.py) · [Voorbeelden](examples/) · [Resultaten](results/) · [Tests](tests/)

## Resultaten bij een gemeenschappelijke stap van 2⁻¹⁶

| Geval | Maximale blokken | Kandidaten | Exact resultaat |
|---|---:|---:|---|
| Oorspronkelijk | 14,689,126,320 | 900 | Lege rij na 101 controles |
| Positieve marge | 14,689,126,320 | 900 | Minimaal uniform budget 19661/16384 |
| Drie toestanden met storing | 1,855,471,170,723,841 | 13,824 | Minimaal uniform budget 169985/131072 |

Alle 240 contracten (startwaarde 20261218) stemmen overeen met de onafhankelijke uitputtende berekening, met 107 eindige en 133 onhaalbare gevallen. Bij 91 contracten zijn ook alle breedtes doorlopen. Een directe berekening per rij bevestigt de drie resultaten bij 16 bits. Bij toestandsstap 1/16 en budget 1,25 kiest het voorbeeld met positieve marge (4,5) fractionele bits uit 0 tot 6 en vereist het 39/32.

Exactheid vereist dat het werkelijke systeem binnen het opgegeven toestandsblok valt. Een rekenlimiet geeft een onbesliste uitkomst. Het rooster dekt niet alle IEEE binary32-waarden. De resultaten certificeren geen industriële veiligheid of uitvoering op een PLC.
