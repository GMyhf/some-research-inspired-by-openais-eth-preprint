import Paper7.OrdinaryMenuBareOriginalOrders
import Paper7.AlgebraBridgeOrdinaryGraphOps
import Paper7.MainUniformSumDispatch

/-! Serialize the actual first positive permissions of the same ordinal square, with the original zero diagonal placeholders, whenever its public copy-count field is available. -/
noncomputable section
namespace Paper7.OrdinaryMenuDiagonal.RegularOwnSigns
open PermissionRaw OrdinaryMenuPublic.PermissionPresentation OrdinaryMenuPublic.PermissionDimensions
open NativeDfsControl NativeDfsControl.Files NativeValueOracle MainUniform MainUniform.Numbers MainUniform.SumDispatch
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages PermissionBridgeOrdinary
open PermanentEncoding HCSwitch HCPermissions OrdinaryPermissions GlobalParityHamiltonianPermission OriginalGraph
open scoped Classical

private def bit {n K:ℕ} (G:Fin n→Fin n→Bool) (i:Fin (n*n*(K+1))):Bool:=
  let u:Fin (n*n)×Fin (K+1):=finProdFinEquiv.symm i
  let e:Fin n×Fin n:=finProdFinEquiv.symm u.1
  !(decide (e.1.val=e.2.val)) && (!(decide (u.2.val=1)) || G e.1 e.2)

private theorem dense_bit {d K:ℕ} (G:Fin (d+1)→Fin (d+1)→Bool) (pos:0<K) (i:Fin ((d+1)*(d+1)*(K+1))):
    dense (encoded (⟨0,pos⟩:Fin K) G) i=bit (K:=K) G i:=by
  let u:Fin ((d+1)*(d+1))×Fin (K+1):=finProdFinEquiv.symm i
  let e:Fin (d+1)×Fin (d+1):=finProdFinEquiv.symm u.1
  have spec:∀(v:Fin (K+1)),(if h:loopless (d+1) e.1 e.2=true then
      Fin.cases ((encoded (⟨0,pos⟩:Fin K) G) (.inl ⟨e,h⟩))
        (fun j=>(encoded (⟨0,pos⟩:Fin K) G) (.inr (⟨e,h⟩,j))) v else false)=
      (!(decide (e.1.val=e.2.val)) && (!(decide (v.val=1)) || G e.1 e.2)):=by
    by_cases same:e.1=e.2
    · intro v;rw [dif_neg (show ¬loopless (d+1) e.1 e.2=true by simp [loopless,same]),decide_eq_true (congrArg Fin.val same)];rfl
    · have diff:e.1.val≠e.2.val:=fun h=>same (Fin.ext h)
      have allowed:loopless (d+1) e.1 e.2=true:=decide_eq_true same
      intro v;rw [dif_pos allowed,decide_eq_false diff];simp only [Bool.not_false,Bool.true_and]
      refine Fin.cases ?_ (fun j=>?_) v
      · rfl
      · change (if j=(⟨0,pos⟩:Fin K) then G e.1 e.2 else true)=(!(decide (j.val+1=1)) || G e.1 e.2)
        by_cases h:j.val=0
        · rw [if_pos (show j=(⟨0,pos⟩:Fin K) from Fin.ext h),decide_eq_true (show j.val+1=1 by omega)];rfl
        · rw [if_neg (show j≠(⟨0,pos⟩:Fin K) from fun eq=>h (congrArg Fin.val eq)),decide_eq_false (show j.val+1≠1 by omega)];rfl
  exact spec u.2

attribute [local irreducible] Computes Prints

theorem write_bits {α:Type} (s:α→Word) (g:α→GraphFile) (k:α→ℕ) (positive:∀x,0<(g x).n)
    (raw:Computes s (fun x=>(g x).raw)) (copies:N s k):
    Computes s (fun x=>List.ofFn (bit (K:=k x) (g x).edge)):=by
  let n:=fun x=>(g x).n
  let width:=fun x=>k x+1
  let mass:=fun x=>n x*n x*width x
  let src:=key s (n:=mass)
  let u:=fun z:Item mass=>finProdFinEquiv.symm z.2
  let e:=fun z:Item mass=>finProdFinEquiv.symm (u z).1
  have tok:Computes src (s∘Sigma.fst):=SumDispatch.source s mass
  have count_:N s n:=raw.first
  have countAt:=tok.then_ (count_.reindex Sigma.fst)
  have stride:N s width:=plus copies (const s 1)
  have widthAt:=tok.then_ (stride.reindex Sigma.fst)
  have field:N src (fun z:Item mass=>z.2.val):=ordinal s mass
  have wp (z:Item mass):0<width z.1:=Nat.zero_lt_succ _
  have gp (z:Item mass):0<n z.1:=positive z.1
  have loc:N src (fun z=>(u z).1.val):=quot field widthAt wp
  have tag:N src (fun z=>(u z).2.val):=rem_ field widthAt wp
  have row:N src (fun z=>(e z).1.val):=quot loc countAt gp
  have col:N src (fun z=>(e z).2.val):=rem_ loc countAt gp
  have edge:=GraphFile.read_edge src (g∘Sigma.fst) (tok.then_ (raw.reindex Sigma.fst)) (fun z=>(e z).1) (fun z=>(e z).2) row col
  have cell:=and_ (negate (equals row col)) (or_ (negate (equals tag (const src 1))) edge)
  exact (table_write s mass (fun x=>bit (K:=k x) (g x).edge) (mul (mul count_ count_) stride) cell).congr
    (fun x=>(table_ofFn _))

theorem at_own_order {α:Type} (s:α→Word) (d:α→ℕ) (G:∀x,Fin (d x+1)→Fin (d x+1)→Bool)
    (raw:Prints s (fun x=>(⟨d x+1,G x⟩:GraphFile).raw))
    (copies:Prints s (fun x=>tally (PhysicalCells.printedK (d x+1)))):
    Prints s (fun x=>PermissionRaw.source (OriginalGraph.ofGraph (G x))):=by
  have got:=write_bits s (fun x=>(⟨d x+1,G x⟩:GraphFile)) (fun x=>PhysicalCells.printedK (d x+1))
    (fun _=>Nat.zero_lt_succ _) raw.computes copies.computes
  apply (Capped.totalize got).congr
  intro x
  change List.ofFn _=Fields.bits (Fields.word (List.ofFn (dense (encoded (⟨0,PrintedWidths.positive_copies _⟩) (G x)))))
  rw [Fields.bits_word];apply congrArg List.ofFn;funext i
  exact (dense_bit (G x) (PrintedWidths.positive_copies _) i).symm
#print axioms at_own_order
end Paper7.OrdinaryMenuDiagonal.RegularOwnSigns
