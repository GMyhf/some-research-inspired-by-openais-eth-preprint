import Paper7.NativeDfsInheritedSpins

/-! The original port-order API for both parent sides, including
isolated vertices and edges whose two halves survive in one group. -/
noncomputable section
namespace Paper7.NativeDfsNetwork.PortWords
variable {E V W G:ℕ} (x:Fin E→Fin V) (y:Fin E→Fin W) (r:Fin V→Fin G) (c:Fin W→Fin G) (g:Fin G)

abbrev rowPort (v:{i:Fin V//r i=g}) (e:{j:Fin E//x j=v.val}):
    {z:Fin (childE x y r c g)//leftID x y r c g z=oldNumber r c g (.inl v)}:=
  rowMap x y r c g v e

theorem row_strict (v:{i:Fin V//r i=g}):StrictMono (rowPort x y r c g v):=
  row_sorted x y r c g v

abbrev colPort (v:{i:Fin W//c i=g}) (e:{j:Fin E//y j=v.val}):
    {z:Fin (childE x y r c g)//leftID x y r c g z=oldNumber r c g (.inr v)}:=
  colMap x y r c g v e

theorem col_strict (v:{i:Fin W//c i=g}):StrictMono (colPort x y r c g v):=
  col_sorted x y r c g v

end Paper7.NativeDfsNetwork.PortWords
#print axioms Paper7.NativeDfsNetwork.PortWords.row_word
#print axioms Paper7.NativeDfsNetwork.PortWords.col_word
