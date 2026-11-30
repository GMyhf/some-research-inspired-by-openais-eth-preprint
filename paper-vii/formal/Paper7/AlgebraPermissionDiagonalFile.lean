import Paper7.AlgebraPermissionDiagonalSource

/-! The same ordinary padded clause file has the claimed model
count and widths, the same original logarithm, and the exact quota
of each complete ordered pair on the measured pure layout. -/
namespace Paper7.PermissionDiagonalFile
open DefinitionalCNF CNFCloning SourceFormula SourceSeats NativeNetwork PermissionDiagonalGeometry
  PermissionDiagonalOrder PermissionDiagonalLayout
open scoped Classical
attribute [local instance] Classical.propDecidable
variable {V:Type} [Fintype V] (F:CNF V) (j p:ℕ)
local notation "P" => PermissionDiagonalPairing.all_ F j
local notation "γ" => gamma F j
local notation "I" => ids F j
local notation "ow" => sideOwner (G F j)
local notation "T" => PermissionUniversalWord.old (G F j) p
noncomputable abbrev net:=Netw γ I ow T

theorem hard:contraction (net F j p)=(Fintype.card {x:V→Bool //Holds F x}:FinitePrecision.Word p):=by
  have eq:T=physicalTable (G F j) (fun _ _=>(1:FinitePrecision.Word p)):=by
    funext v z;exact PermissionUniversalWord.actual_old (G F j) v z
  change contraction (ExposedOrdinary.network ow T (fun _:Units F j=>false))=_
  rw [eq,PermissionUniversalLiteralPadding.hard,Fintype.card_congr (models F j)]

omit [Fintype V] in
theorem width_aug (small:∀C∈F,C.length≤3) (g:ℕ):∀C∈PermissionDiagonalCNF.actual F g,C.length≤3:=by
  intro C mem
  obtain ⟨i,rfl⟩:=List.mem_ofFn.mp mem
  rcases (PermissionDiagonalCNF.order F g).symm i with a|⟨v,c⟩
  · simpa [PermissionDiagonalCNF.clause,PermissionUniversalAuxCNF.copyClause] using small F[a] (List.getElem_mem ..)
  · simp only [PermissionDiagonalCNF.clause,PermissionUniversalAuxCNF.copyClause,List.length_map]
    fin_cases c <;> decide

theorem three (small:∀C∈F,C.length≤3):∀C∈file F j,C.length≤3:=
  PermissionUniversalLiteralPadding.width (G F j) (Units F j) (width_aug F small (bank F j))

theorem quota (c:Cell (order_ F j+2) 64):
    let N:=net F j p
    Fintype.card {q:N.E // (rowWord γ I P (N.left q),colWord γ I P (N.right q))=c}=
      copies_ F j*4*2^(order_ F j+2):=PermissionDiagonalLayout.quota γ I P ow T c

#print axioms hard
#print axioms three
#print axioms quota
end Paper7.PermissionDiagonalFile
