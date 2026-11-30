import Paper7.AlgebraArcFactors
import Paper7.AlgebraTourSampling

/-! Every physical cut on the positively pinned copies induces a
coloring of the actual loopless directed arcs after selecting one
representative per arc; both quantitative margins are established
simultaneously on a single representative map. -/

namespace Paper7.CopyCuts
open HCSwitch HCPermissions OrdinaryPermissions PermanentEncoding MixedDraw SourceSampling
open scoped Classical BigOperators

variable {Q:Type} [Fintype Q] {N K:ℕ}
abbrev Edge (N:ℕ) := PermanentEncoding.Edge (loopless N)

def arrows (N:ℕ) : Edge N ≃ TourSampling.Arrow (Fin N) where
  toFun e:=⟨fun b:Bool=>if b then e.val.2 else e.val.1,by
    have h:e.val.1≠e.val.2:=of_decide_eq_true e.property
    intro x y;cases x <;> cases y <;> simp [h,h.symm]⟩
  invFun e:=⟨(e false,e true),decide_eq_true (fun h=>Bool.noConfusion (e.injective h))⟩
  left_inv _:=rfl
  right_inv e:=by ext b;cases b <;> rfl

theorem edge_card : Fintype.card (Edge N)=N*(N-1) := by
  rw [Fintype.card_congr (arrows N)]
  simp [TourSampling.Arrow,Nat.descFactorial_succ,Nat.mul_comm]

variable (c:Q→Edge N→Fin K→Bool) (ρ:Edge N→Fin K)
def color (q:Q) (a:Arc (Fin N)) : Bool :=
  if h:loopless N a.1 a.2=true then c q ⟨a,h⟩ (ρ ⟨a,h⟩) else false

omit [Fintype Q] in
theorem on_edge (q:Q) (a:Edge N) : color c ρ q a.val=c q a (ρ a) := by simp [color,a.property]

def colorsEquiv (q:Q) (b:Bool) :
    ↥(colors (color c ρ q) b) ≃ {e:Edge N //c q e (ρ e)=b} where
  toFun a:=by
    have z: a.val.1≠a.val.2 ∧color c ρ q a.val=b:=(Finset.mem_filter.mp a.property).2
    let e:Edge N:=⟨a.val,decide_eq_true z.1⟩
    exact ⟨e,(on_edge c ρ q e).symm.trans z.2⟩
  invFun z:=⟨z.val.val,Finset.mem_filter.mpr ⟨Finset.mem_univ _,of_decide_eq_true z.val.property,(on_edge c ρ q _).trans z.property⟩⟩
  left_inv _:=rfl
  right_inv _:=rfl

omit [Fintype Q] in
theorem true_count (q:Q) : ((colors (color c ρ q) true).card:ℚ)=live c q ρ := by
  have z:=Fintype.card_congr (colorsEquiv c ρ q true)
  rw [Fintype.card_coe] at z
  rw [z,←MainAverage.sum_indicator_card]
  apply Finset.sum_congr rfl;intro e _
  cases v:c q e (ρ e) <;> simp [MainAverage.indicator]

omit [Fintype Q] in
theorem total (q:Q) :
    (colors (color c ρ q) false).card+(colors (color c ρ q) true).card=N*(N-1) := by
  rw [←edge_card]
  have a:=Fintype.card_congr (colorsEquiv c ρ q false)
  have b:=Fintype.card_congr (colorsEquiv c ρ q true)
  rw [Fintype.card_coe] at a b
  rw [a,b]
  let f:=fun e:Edge N=>c q e (ρ e)
  have h:=Fintype.card_congr (Equiv.sigmaFiberEquiv f)
  simpa only [Fintype.card_sigma,Fintype.sum_bool,add_comm] using h

theorem balanced [Nonempty (Fin K)]
    (lo:∀q,(Fintype.card (Edge N):ℚ)*K/10≤population c q)
    (hi:∀q,population c q≤9*Fintype.card (Edge N)*K/10) (room:100*Fintype.card Q≤N*(N-1)) :
    ∃ρ:Edge N→Fin K,∀q h,N*(N-1)≤20*(colors (color c ρ q) h).card := by
  obtain ⟨rep,good⟩:=both_margins c (by simpa only [Fintype.card_fin] using lo)
    (by simpa only [Fintype.card_fin] using hi) (by simpa only [edge_card] using room)
  refine ⟨rep,fun q h=>?_⟩
  have g:=good q
  rw [←true_count,edge_card] at g
  have z:=total c rep q
  have l:N*(N-1)≤20*(colors (color c rep q) true).card:=by
    exact_mod_cast (show (N*(N-1):ℕ)≤(20:ℚ)*(colors (color c rep q) true).card by linarith only [g.1])
  have h':20*(colors (color c rep q) true).card≤19*(N*(N-1)):=by
    exact_mod_cast (show (20:ℚ)*(colors (color c rep q) true).card≤19*(N*(N-1):ℕ) by linarith only [g.2])
  cases h <;> omega

#print axioms edge_card
#print axioms colorsEquiv
#print axioms balanced
end Paper7.CopyCuts
