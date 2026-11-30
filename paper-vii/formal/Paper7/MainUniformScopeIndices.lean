import Paper7.MainUniformScopeRaw

/-! Explicit quotient/remainder address map for both source test kinds.
It decodes every original occurrence pair, time and variable pair
using the same rectangular row numbering as the mathematical design. -/
noncomputable section
namespace Paper7.MainUniform.Scope
open NativeDfsControl NativeDfsControl.Files Numbers Labels MainLayout

def split (m n:ℕ) (hm:0<m) (hn:0<n) (a:ℕ):Fin m×Fin n:=
  (⟨a/n%m,Nat.mod_lt _ hm⟩,⟨a%n,Nat.mod_lt _ hn⟩)
theorem split_rank {m n:ℕ} (hm:0<m) (hn:0<n) (i:Fin m) (j:Fin n):
    split m n hm hn (finProdFinEquiv (i,j)).val=(i,j):=by
  apply Prod.ext <;>apply Fin.ext
  · change (j.val+n*i.val)/n%m=i.val
    rw [Nat.add_mul_div_left _ _ hn,Nat.div_eq_of_lt j.isLt,Nat.zero_add,Nat.mod_eq_of_lt i.isLt]
  · change (j.val+n*i.val)%n=j.val
    rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt j.isLt]

namespace Source
def siteIDs (c:Source) (z:ℕ):Fin c.I×Fin c.I:=split c.I c.I c.sites c.sites z
def timeID (c:Source) (z:ℕ):Fin c.Q×Fin (c.V*c.V):=
  split c.Q (c.V*c.V) c.nodes (Nat.mul_pos c.variable_pos c.variable_pos) (z-c.I*c.I)
def varIDs (c:Source) (z:ℕ):Fin c.V×Fin c.V:=split c.V c.V c.variable_pos c.variable_pos (c.timeID z).2.val

theorem inc_code (c:Source) (i j:Fin c.I):(c.codes (.inl (i,j))).val=(finProdFinEquiv (i,j)).val:=rfl
theorem var_code (c:Source) (t:Fin c.Q) (i j:Fin c.V):(c.codes (.inr (t,i,j))).val=
    c.I*c.I+(finProdFinEquiv (t,finProdFinEquiv (i,j))).val:=rfl

theorem site_ids (c:Source) (i j:Fin c.I):c.siteIDs (c.codes (.inl (i,j))).val=(i,j):=
  split_rank _ _ i j
theorem time_id (c:Source) (t:Fin c.Q) (i j:Fin c.V):c.timeID (c.codes (.inr (t,i,j))).val=(t,finProdFinEquiv (i,j)):=by
  rw [timeID,var_code,Nat.add_sub_cancel_left]
  exact split_rank .. 
theorem var_ids (c:Source) (t:Fin c.Q) (i j:Fin c.V):c.varIDs (c.codes (.inr (t,i,j))).val=(i,j):=by
  rw [varIDs,time_id];exact split_rank .. 

def keyAt (c:Source) (z:ℕ) (d:Fin 4):ℕ:=
  let u:=c.siteIDs z;let v:=c.varIDs z
  if z<c.I*c.I then ![(c.var u.1).val,(c.var u.2).val,c.V+(c.fac u.1).val,c.V+(c.fac u.2).val] d
    else ![v.1.val,v.2.val,v.1.val,v.2.val] d
def pay (c:Source) (z:ℕ) (y:Fin 4→Fin c.words):ℕ:=
  if z<c.I*c.I then if y 0=y 1 ∧ y 2=y 3 then c.grp else 0
  else if c.digit (y 0) (c.timeID z).1=c.digit (y 1) (c.timeID z).1 then c.inc else 0

theorem keyAt_eq (c:Source) (e:c.Test) (d:Fin 4):
    c.keyAt (c.codes e).val d=(finSumFinEquiv (c.slots e d)).val:=by
  rcases e with ⟨i,j⟩|⟨t,i,j⟩
  · have lt_:(c.codes (.inl (i,j))).val<c.I*c.I:=(finProdFinEquiv (i,j)).isLt
    simp only [keyAt,if_pos lt_,site_ids,slots]
    fin_cases d <;>rfl
  · have ge:¬(c.codes (.inr (t,i,j))).val<c.I*c.I:=by rw [var_code];omega
    simp only [keyAt,if_neg ge,var_ids,slots]
    fin_cases d <;>rfl

theorem pay_eq (c:Source) (e:c.Test) (y:Fin 4→Fin c.words):c.pay (c.codes e).val y=c.value e y:=by
  rcases e with ⟨i,j⟩|⟨t,i,j⟩
  · exact if_pos ((finProdFinEquiv (i,j)).isLt)
  · have ge:¬(c.codes (.inr (t,i,j))).val<c.I*c.I:=by rw [var_code];omega
    rw [pay,if_neg ge,time_id];rfl

end Source
end Paper7.MainUniform.Scope
#print axioms Paper7.MainUniform.Scope.Source.keyAt_eq
#print axioms Paper7.MainUniform.Scope.Source.pay_eq
