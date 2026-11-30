import Paper7.AlgebraBridgeOrdinaryBits

/-! Finite bit tables with their own actual dimensions. The physical
offset reader and the ordinary batch constructor are uniform in the
dimension and in every entry. -/
noncomputable section
namespace Paper7.PermissionBridgeOrdinary
open NativeDfsControl NativeDfsControl.Files MainUniform.Numbers

def extended {n:ℕ} (f:Fin n→Bool) (j:ℕ):Bool:=if h:j<n then f ⟨j,h⟩ else false
def table {n:ℕ} (f:Fin n→Bool):Word:=bits n (extended f)

theorem extended_at {n:ℕ} (f:Fin n→Bool) (i:Fin n):extended f i.val=f i:=dif_pos i.isLt
theorem table_size {n:ℕ} (f:Fin n→Bool):(table f).length=n:=bits_size ..

theorem table_read {α:Type} {s:α→Word} (n:α→ℕ) (f:(x:α)→Fin (n x)→Bool)
    (k:(x:α)→Fin (n x)) (ix:N s (fun x=>(k x).val))
    (raw:Computes s (fun x=>table (f x))):Computes s (fun x=>[f x (k x)]):=
  (lookup n (fun x=>(k x).val) (fun x=>extended (f x)) (fun x=>(k x).isLt) ix raw).congr
    (fun x=>congrArg (fun b=>[b]) (extended_at (f x) (k x)))

theorem table_write {α:Type} (s:α→Word) (n:α→ℕ) (f:(x:α)→Fin (n x)→Bool)
    (count_:N s n)
    (entry:Computes (fun p:Σx,Fin (n x)=>pair (s p.1) (tally p.2.val))
      (fun p=>[f p.1 p.2])):
    Computes s (fun x=>table (f x)):=by
  apply tabulate s n (fun x=>extended (f x)) count_
  exact entry.congr (fun p=>congrArg (fun b=>[b]) (extended_at (f p.1) p.2).symm)

theorem table_exists {α:Type} {s:α→Word} (n:α→ℕ) (f:(x:α)→Fin (n x)→Bool)
    (raw:Computes s (fun x=>table (f x))):
    Computes s (fun x=>[decide (∃j,f x j=true)]):=by
  apply (any_ n (fun x=>extended (f x)) raw).congr
  intro x
  have iff_:(∃j<n x,extended (f x) j=true)↔∃j,f x j=true:=by
    constructor
    · rintro ⟨j,hj,h⟩
      exact ⟨⟨j,hj⟩,(extended_at (f x) ⟨j,hj⟩) ▸ h⟩
    · rintro ⟨j,hj⟩
      exact ⟨j.val,j.isLt,(extended_at (f x) j).symm ▸ hj⟩
  simp only [iff_]

structure GraphFile where
  n:ℕ
  edge:Fin n→Fin n→Bool

namespace GraphFile
def cells (g:GraphFile) (i:Fin (g.n*g.n)):Bool:=
  g.edge (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2
def raw (g:GraphFile):Word:=pair (tally g.n) (table g.cells)

theorem size (g:GraphFile):g.raw.length=2*g.n+g.n*g.n+1:=by
  simp only [raw,NativeDfsLeaf.Product.pair_size,tally,List.length_replicate,table_size]

variable {α:Type} (s:α→Word) (g:α→GraphFile)
  (src:Computes s (fun x=>(g x).raw))
include src

theorem dimension:N s (fun x=>(g x).n):=src.first

theorem read_edge (i j:(x:α)→Fin (g x).n)
    (row:N s (fun x=>(i x).val)) (col:N s (fun x=>(j x).val)):
    Computes s (fun x=>[(g x).edge (i x) (j x)]):=by
  let pos:=fun x=>finProdFinEquiv (i x,j x)
  have ix:N s (fun x=>(pos x).val):=plus col (mul (dimension s g src) row)
  apply (table_read (fun x=>(g x).n*(g x).n) (fun x=>(g x).cells) pos ix src.second).congr
  intro x
  simp only [cells,pos,Equiv.symm_apply_apply]

end GraphFile
end Paper7.PermissionBridgeOrdinary
#print axioms Paper7.PermissionBridgeOrdinary.table_write
#print axioms Paper7.PermissionBridgeOrdinary.GraphFile.read_edge
