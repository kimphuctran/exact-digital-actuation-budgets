# Budgets exacts d’actionnement numérique (EDAB)

[English](README.md) · **Français** · [Nederlands](README.nl.md) · [Tiếng Việt](README.vi.md)

Kim Phuc Tran. *Exact digital actuation budgets and minimum command precision for robust control*.

1. Univ. Lille, ENSAIT, ULR 2461 – GEMTEX – Génie et Matériaux Textiles, F-59000 Lille, France
2. International Chair in Data Science and Explainable Artificial Intelligence, International Research Institute for Artificial Intelligence and Digital Transformation (IAD), Dong A University, 33 Xo Viet Nghe Tinh Street, Hoa Cuong Ward, Da Nang, Vietnam

## Article et démonstrations · R4

[Texte intégral](publication/dist/EDAB_Automatica_R4_Manuscript.pdf) · [LaTeX](publication/dist/EDAB_Automatica_R4_Source.zip) · [S1 · Code et données](publication/dist/EDAB_Automatica_R4_S1.zip) · [S2 · Preuves Lean](publication/dist/EDAB_Automatica_R4_S2.zip) · [Dossier complet](publication/dist/EDAB_Automatica_R4_Package.zip)

Les huit fichiers Lean contiennent 135 déclarations vérifiées. Le guide indique leur correspondance avec les onze résultats et les quatre exemples. Les comparaisons numériques sont reproductibles à partir de S1.

[Guide des preuves](formal/README.md) · [Rapport Lean](publication/Lean_report.txt) · [Vérifications numériques](publication/Numerical_report.txt)

## Étude de reproductibilité

Le [guide de reproduction](reproduction/README.md) couvre 480 systèmes pour toutes les largeurs admissibles et 305 décisions à information fixée. Avec 16 bits fractionnaires par borne observée, le modèle de référence exige 18 bits fractionnaires par canal de commande. Le solveur accepte toute diagonale de la matrice d’état et optimise la précision avec ou sans plafonds par canal. Le tableau de bord et le répertoire des résultats ci-dessous décrivent les trois modèles initiaux.

    sh reproduction/reproduce.sh --no-plot

[Python API](edab/precision.py) · [CSV](reproduction/sweep.csv) · [JSON](reproduction/cross_check.json)


EDAB calcule exactement le budget commun minimal dans la boîte d’information la plus défavorable. Le modèle linéaire couplé utilise des coefficients rationnels, des gains d’entrée diagonaux et des actions sur grille finie. Les pas des états et des commandes sont indépendants. Les classes de résidus réduisent les boîtes à leurs représentants extrêmes. Une ligne sans commande admissible fournit une preuve d’irréalisabilité qu’un budget plus élevé ne peut lever.

Travail distinct sur la commande continue · [exact-actuation-budgets](https://github.com/kimphuctran/exact-actuation-budgets).

## Tableau de bord des résultats

Après avoir téléchargé ou cloné le dépôt, ouvrez le [tableau de bord](docs/results-dashboard.html) dans votre navigateur. Il fonctionne hors ligne. Sélectionnez **Français** dans le menu en haut de la page.

![Tableau de bord des résultats](docs/images/interface.webp)

Calculs de référence exacts en nombres rationnels. Un budget numérique manquant signale une ligne vide qui rend le problème irréalisable. Les exemples à trois états et à marge positive comparent les candidats issus des résidus à la famille complète des boîtes maximales.

## Reproduire les résultats

Depuis la racine du dépôt, utilisez Python 3.10 ou plus récent. La bibliothèque standard suffit pour les calculs, les tests et les expériences.

```bash
python -m unittest discover -s tests -v
python run_experiments.py
python verify_study.py
python -m edab examples/original.json --state-bits 16 --action-bits 16
python -m edab examples/positive_margin.json --state-bits 16 --action-bits 16
```

Pour régénérer le graphique

```bash
python -m pip install matplotlib numpy
python docs/plot_resolution.py
```

[Solveur](edab/certify.py) · [Exemples](examples/) · [Résultats](results/) · [Tests](tests/)

## Résultats au pas commun 2⁻¹⁶

| Cas | Boîtes maximales | Candidats | Résultat exact |
|---|---:|---:|---|
| Initial | 14,689,126,320 | 900 | Ligne vide après 101 vérifications |
| Marge positive | 14,689,126,320 | 900 | Budget uniforme minimal 19661/16384 |
| Trois états perturbés | 1,855,471,170,723,841 | 13,824 | Budget uniforme minimal 169985/131072 |

Les 240 contrats (graine 20261218) concordent avec l’énumération indépendante, dont 107 budgets finis et 133 cas irréalisables. Pour 91 contrats, toutes les largeurs ont aussi été énumérées. Le calcul direct sur chaque ligne confirme les trois résultats à 16 bits. À pas d’état 1/16, l’exemple à marge positive retient (4,5) bits fractionnaires parmi 0 à 6 pour un budget de 1,25 et requiert 39/32.

L’exactitude suppose que l’état réel est inclus dans la boîte du modèle déclaré. Une limite de calcul conduit à une réponse indéterminée. Le réseau discret ne couvre pas tout IEEE binary32. Les résultats ne certifient ni la sécurité industrielle ni l’exécution sur automate.
