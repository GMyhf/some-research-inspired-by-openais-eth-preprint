import Paper7.AlgebraPermissionExposedFirstFitRank
import Mathlib.Algebra.BigOperators.Fin

/-! Consecutively numbered source owners are put in residue classes.
A source owner of degree at most D contributes at most D of the real
two-ended wires; no distributional or coloring assumption is needed. -/
namespace Paper7.PermissionExposedFirstFit
open Finset
open scoped BigOperators
variable {s q n:ℕ} [NeZero q]

def bucket (v:Fin s):Fin q:=⟨v.val%q,Nat.mod_lt _ (NeZero.pos q)⟩
def rowSet (s:ℕ) (r:Fin q):Finset (Fin s):=univ.filter (fun v=>bucket v=r)

theorem row_card (s:ℕ) (r:Fin q):(rowSet s r).card≤s/q+1:=by
  let f (x:rowSet s r):Fin (s/q+1):=⟨x.val.val/q,Nat.lt_succ_of_le (Nat.div_le_div_right x.val.isLt.le)⟩
  have inj:Function.Injective f:=by
    intro a b h
    have qa:a.val.val/q=b.val.val/q:=congrArg Fin.val h
    have ha:bucket a.val=r:=(mem_filter.mp a.property).2
    have hb:bucket b.val=r:=(mem_filter.mp b.property).2
    have mod_:a.val.val%q=b.val.val%q:=congrArg Fin.val (ha.trans hb.symm)
    apply Subtype.ext;apply Fin.ext
    calc a.val.val = a.val.val%q+q*(a.val.val/q):=(Nat.mod_add_div _ _).symm
         _ = b.val.val%q+q*(b.val.val/q):=by rw [qa,mod_]
         _ = b.val.val:=Nat.mod_add_div _ _
  simpa only [Fintype.card_coe,Fintype.card_fin] using Fintype.card_le_of_injective f inj

theorem fiber_load (o:Fin n×Bool→Fin s) (D:ℕ)
    (degree:∀v,Fintype.card {i:Fin n×Bool // o i=v}≤D) (r:Fin q):
    (univ.filter fun i:Fin n×Bool=>bucket (o i)=r).card≤D*(s/q+1):=by
  let t:=univ.filter (fun i:Fin n×Bool=>bucket (o i)=r)
  have maps (a:Fin n×Bool) (ha:a∈t):o a∈rowSet s r:=
    mem_filter.mpr ⟨mem_univ _,(mem_filter.mp ha).2⟩
  have fibers (v:Fin s) (_:v∈rowSet s r):(t.filter (fun a=>o a=v)).card≤D:=by
    apply le_trans (card_le_card (show t.filter (fun a=>o a=v)⊆univ.filter (fun a=>o a=v) from
      fun a ha=>mem_filter.mpr ⟨mem_univ _,(mem_filter.mp ha).2⟩))
    simpa only [Fintype.card_subtype] using degree v
  exact (card_le_mul_card_image_of_maps_to maps D fibers).trans (Nat.mul_le_mul_left D (row_card s r))

def ends (o:Fin n×Bool→Fin s) (i:ℕ):Pair q:=
  if h:i<n then (bucket (o (⟨i,h⟩,false)),bucket (o (⟨i,h⟩,true))) else (0,0)

omit [NeZero q] in
theorem sum_mass (es:ℕ→Pair q) (N:ℕ) (r:Fin q):
    (∑i:Fin N,charge (es i.val) r)=mass es N r:=by
  induction N with
  | zero=>simp [mass]
  | succ N ih=>rw [Fin.sum_univ_castSucc,mass_succ];simp only [Fin.coe_castSucc,Fin.val_last,ih]

theorem mass_count (o:Fin n×Bool→Fin s) (r:Fin q):
    mass (ends (q:=q) o) n r=(univ.filter fun i:Fin n×Bool=>bucket (o i)=r).card:=by
  rw [←sum_mass,card_filter,Fintype.sum_prod_type]
  apply sum_congr rfl;intro i _
  rw [Fintype.sum_bool]
  simp only [ends,i.isLt,dif_pos,Fin.eta,charge]
  simp only [eq_comm (a:=r),Nat.add_comm]

theorem sparse (o:Fin n×Bool→Fin s) (D:ℕ)
    (degree:∀v,Fintype.card {i:Fin n×Bool // o i=v}≤D) (r:Fin q):
    mass (ends o) n r≤D*(s/q+1):=(mass_count o r).le.trans (fiber_load o D degree r)

#print axioms sparse
end Paper7.PermissionExposedFirstFit
