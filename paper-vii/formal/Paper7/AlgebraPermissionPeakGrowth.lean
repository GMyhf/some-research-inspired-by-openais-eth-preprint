import Paper7.AlgebraPermissionPeakBudget
import Paper7.MainSparseOptimization

/-! Fixed-width and logarithmic-width receiver families force a realized
exponent of order 2^(N/log N) and 2^(N/log² N), respectively. The same
inequality gives the cumulative schedule depth and excludes zero phases. -/
namespace Paper7.PermissionPeakGrowth
open Finset Filter PermissionPeakBudget PermissionPeakCapacity
open scoped Topology BigOperators

def slope (E D:ℕ):=(3*D+2)*E+(D*D+5*D+2)
def constant (G F H E D:ℕ):=G*(F+H*slope E D+2*D*H)+1

theorem split (u E D t:ℕ) (hu:1≤u):exponent (E*u) D t≤slope E D*u+2*D*t:=by
  have h:=Nat.mul_le_mul_left (D*D+5*D+2) hu
  unfold exponent slope;nlinarith only [h]

theorem bound (N g G F H E D β u t:ℕ) (hu:1≤u) (geom:N≤G*g*u)
    (logprice:g≤F*u+(H*u^β)*exponent (E*u) D t):
    N≤constant G F H E D*u^(β+2)+constant G F H E D*u^(β+1)*t:=by
  let V:=u^β
  have vpos:1≤V:=Nat.one_le_pow β u hu
  have fu:F*u≤F*u*V:=Nat.le_mul_of_pos_right _ vpos
  have gs:g≤(F+H*slope E D)*V*u+(2*D*H)*V*t:=by
    apply logprice.trans
    calc F*u+(H*V)*exponent (E*u) D t≤F*u*V+(H*V)*(slope E D*u+2*D*t):=Nat.add_le_add fu (Nat.mul_le_mul_left _ (split u E D t hu))
         _=_:=by ring
  let K:=constant G F H E D
  have c1:G*(F+H*slope E D)≤K:=by dsimp [K,constant];nlinarith only [Nat.zero_le (G*(2*D*H))]
  have c2:G*(2*D*H)≤K:=by dsimp [K,constant];nlinarith only [Nat.zero_le (G*(F+H*slope E D))]
  calc N≤G*g*u:=geom
       _≤G*((F+H*slope E D)*V*u+(2*D*H)*V*t)*u:=Nat.mul_le_mul_right u (Nat.mul_le_mul_left G gs)
       _=G*(F+H*slope E D)*(V*u^2)+G*(2*D*H)*(V*u*t):=by ring
       _≤K*(V*u^2)+K*(V*u*t):=Nat.add_le_add (Nat.mul_le_mul_right _ c1) (Nat.mul_le_mul_right _ c2)
       _=_:=by dsimp [V,K];rw [pow_add,pow_succ u β];ring

theorem eventual (G F H E D β:ℕ):∀ᶠ N:ℕ in atTop,
    let u:=Nat.clog 2 N
    let K:=constant G F H E D
    ∀{J:Type} [Fintype J] (n m h p:J→ℕ) (L:J→List ℕ) (k g:ℕ),
      N≤G*g*u→(∀j,g≤m j)→1/(k+1:ℚ)≤∑j,(n j:ℚ)/(2:ℚ)^m j→(k+1)*Fintype.card J≤2^(F*u)→
      (∀j,h j≤H*u^β)→(∀j,h j≤2^(E*u))→(∀j,p j≤2^(E*u))→(∀j,(L j).length≤D)→
      (∀j,Model (n j) (h j) (p j) (L j) (E*u))→
      ∃j,∃a∈L j,0<N/(2*K*u^(β+1)) ∧ N/(2*K*u^(β+1))≤FinitePrecision.depthOfSchedule (L j) ∧ 2^(N/(2*K*u^(β+1)))≤a+1:=by
  let K:=constant G F H E D
  filter_upwards [MainSparse.clog_power_eventually (4*K) (β+2),eventually_ge_atTop 2] with N space large
  let u:=Nat.clog 2 N
  have hu:1≤u:=Nat.clog_pos (by decide) large
  have pos:0<K:=by dsimp [K,constant];omega
  dsimp only
  intro J instJ n m h p L k g geom gaps price poly coords hs ps phase models
  let t:=Nat.log 2 (peak L+1)
  have model (j):n j≤2^(h j*exponent (E*u) D t):=model_bound _ _ _ D _ _ _ (models j) (hs j) (ps j) (phase j) (cap L j)
  have log_:=PermissionPeakBudget.logarithm n m h L k g u (E*u) H D β F gaps price poly coords model
  have lim:=bound N g G F H E D β u t hu geom log_
  let b:=K*u^(β+1)
  have bp:0<b:=Nat.mul_pos pos (pow_pos hu _)
  have room:4*(b*u)≤N:=by simpa only [b,K,u,pow_succ (Nat.clog 2 N) (β+1),Nat.mul_assoc] using space
  have both:N≤b*u+b*t:=by simpa only [b,K,pow_succ u (β+1),Nat.mul_assoc] using lim
  have bu:b≤b*u:=Nat.le_mul_of_pos_right _ hu
  have lower:0<N/(2*b):=Nat.div_pos (by omega) (by omega)
  have gt:N/(2*b)≤t:=Nat.div_le_of_le_mul (by nlinarith only [room,both])
  have power:2^(N/(2*b))≤peak L+1:=(Nat.pow_le_pow_right (by decide) gt).trans (Nat.pow_log_le_self 2 (by omega))
  have pp:0<peak L:=by have:=Nat.pow_le_pow_right (n:=2) (by decide) (show 1≤N/(2*b) from lower);omega
  obtain ⟨j,a,member,eq_⟩:=attained L pp
  have inDepth:Nat.log 2 (a+1)≤FinitePrecision.depthOfSchedule (L j):=by
    generalize L j=l at member ⊢
    induction l with
    | nil=>simp at member
    | cons v l ih=>simp only [List.mem_cons] at member;rcases member with rfl|in_;simp [FinitePrecision.depthOfSchedule];exact (ih in_).trans (Nat.le_add_right ..)
  change ∃j,∃a∈L j,0<N/(2*K*u^(β+1)) ∧ _
  have den:2*K*u^(β+1)=2*b:=Nat.mul_assoc ..
  refine ⟨j,a,member,by rw [den];exact lower,?_,?_⟩
  · rw [den];apply gt.trans;simpa only [t,←eq_] using inDepth
  · rw [den,eq_];exact power

#print axioms bound
#print axioms eventual
end Paper7.PermissionPeakGrowth
