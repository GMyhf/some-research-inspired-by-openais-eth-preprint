import Paper7.AlgebraBridgeOrdinaryGraphOps
import Paper7.AlgebraBridgeOrdinaryCases

/-! Ordinary reads of zero-padded graph matrices. Out-of-range cells
are tested from their actual dimensions and do not perform an invalid
table read. This permits physical disjoint sums of unknown components. -/
noncomputable section
namespace Paper7.PermissionBridgeOrdinary
open NativeDfsControl NativeDfsControl.Files MainUniform MainUniform.Numbers

theorem extended_read {α:Type} (s:α→Word) (n:α→ℕ) (f:(x:α)→Fin (n x)→Bool) (j:α→ℕ)
    (dim:N s n) (index:N s j) (bank:Computes s (fun x=>table (f x))):
    Computes s (fun x=>[extended (f x) (j x)]):=by
  let flag:=fun x=>decide (j x<n x)
  have test:Computes s (fun x=>[flag x]):=lt_ index dim
  have no:Computes (s∘Subtype.val (p:=fun x=>flag x=false))
      (fun p=>[extended (f p.val) (j p.val)]):=by
    apply (constant _ [false]).computes.congr
    intro p
    have h:¬j p.val<n p.val:=of_decide_eq_false p.property
    simp only [extended,dif_neg h]
  have yes:Computes (s∘Subtype.val (p:=fun x=>flag x=true))
      (fun p=>[extended (f p.val) (j p.val)]):=by
    let k:=fun p:{x:α//flag x=true}=>(⟨j p.val,of_decide_eq_true p.property⟩:Fin (n p.val))
    apply (table_read (fun p:{x:α//flag x=true}=>n p.val) (fun p=>f p.val) k
      (index.reindex Subtype.val) (bank.reindex Subtype.val)).congr
    intro p
    exact congrArg (fun b=>[b]) (extended_at (f p.val) (k p)).symm
  exact cases_file s _ flag test no yes

namespace GraphFile
def atNat (g:GraphFile) (i j:ℕ):Bool:=
  if h:i < g.n ∧ j < g.n then g.edge ⟨i,h.1⟩ ⟨j,h.2⟩ else false

theorem atNat_in (g:GraphFile) (i j:Fin g.n):g.atNat i.val j.val=g.edge i j:=dif_pos ⟨i.isLt,j.isLt⟩
theorem atNat_out_left (g:GraphFile) (i j:ℕ) (h:g.n ≤ i):g.atNat i j=false:=by
  apply dif_neg
  omega
theorem atNat_out_right (g:GraphFile) (i j:ℕ) (h:g.n ≤ j):g.atNat i j=false:=by
  apply dif_neg
  omega

theorem read_nat {α:Type} (s:α→Word) (g:α→GraphFile) (src:Computes s (fun x=>(g x).raw))
    (row col:α→ℕ) (ri:N s row) (ci:N s col):
    Computes s (fun x=>[(g x).atNat (row x) (col x)]):=by
  have dim:=dimension s g src
  have offset:=plus ci (mul dim ri)
  have got:=extended_read s (fun x=>(g x).n*(g x).n) (fun x=>(g x).cells)
    (fun x=>col x+(g x).n*row x) (mul dim dim) offset src.second
  apply (and_ (and_ (lt_ ri dim) (lt_ ci dim)) got).congr
  intro x
  by_cases hr:row x<(g x).n
  · by_cases hc:col x<(g x).n
    · let i:Fin (g x).n:=⟨row x,hr⟩
      let j:Fin (g x).n:=⟨col x,hc⟩
      have lookup:extended (g x).cells (col x+(g x).n*row x)=(g x).edge i j:=
        (extended_at (g x).cells (finProdFinEquiv (i,j))).trans
          (by simp only [cells,Equiv.symm_apply_apply])
      have direct:(g x).atNat (row x) (col x)=(g x).edge i j:=dif_pos ⟨hr,hc⟩
      rw [direct]
      simp only [hr,hc,decide_true,Bool.true_and,lookup]
    · simp only [hr,hc,decide_true,decide_false,Bool.and_false,Bool.false_and]
      rw [atNat_out_right _ _ _ (by omega)]
  · simp only [hr,decide_false,Bool.false_and]
    rw [atNat_out_left _ _ _ (by omega)]

end GraphFile
end Paper7.PermissionBridgeOrdinary
#print axioms Paper7.PermissionBridgeOrdinary.extended_read
#print axioms Paper7.PermissionBridgeOrdinary.GraphFile.read_nat
