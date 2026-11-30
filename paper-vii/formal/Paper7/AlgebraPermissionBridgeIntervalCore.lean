import Paper7.AlgebraPermissionBridgeOracleBlocks
import Paper7.AlgebraPermissionBridgeIntervals

/-! Treat an arbitrary contiguous interval as a hidden core among genuine
four- or six-vertex switches. Its graph and its internal order can be
arbitrary. Across every other ordered cut there is only the one physical
next-vertex connector. -/
namespace Paper7.PermissionBridgeIntervalCore
open Finset PermissionBridgeReach PermissionBridgeLayout PermissionBridgeMarked PermissionBridgeIntervals
open scoped Classical

def contract (lo hi t:ℕ):ℕ:=min t lo+(t-hi)

theorem mono (lo hi:ℕ):Monotone (contract lo hi):=by intro x y h;unfold contract;omega

theorem center {lo hi t:ℕ}(h:lo≤hi):contract lo hi t=lo ↔ lo≤t ∧ t≤hi:=by unfold contract;omega

variable {V B:Type} [Fintype V] [LinearOrder V] {m:ℕ} (p:B×Fin (m+1)↪V)(tm:V→ℕ)(inj:Function.Injective tm)
  (slots:∀b (j:Fin (m+1)),tm (p (b,j))=tm (p (b,0))+j.val)
  (bad:Finset V) (lo hi:ℕ)(lh:lo≤hi) (when_:∀x,x∈bad↔lo≤tm x ∧ tm x≤hi)
  (off:∀t,p t∉bad)

noncomputable def level_ (x:V):ℕ:=contract lo hi (level p tm x)

include when_ off lh in
omit [Fintype V] [LinearOrder V] in
theorem middle (x:V):level_ p tm lo hi x=lo ↔ x∈bad :=by
  rw [level_,center lh]
  by_cases hit:∃t,p t=x
  · obtain ⟨⟨b,i⟩,rfl⟩:=hit
    rw [on,←when_]
    exact iff_of_false (off _) (off _)
  · rw [show level p tm x=tm x from dif_neg hit,when_]

include when_ off lh inj slots in
theorem structure_ (G:Graph V)(width:m+1≤6) (step:∀x y,G x y=true→
    (x∈bad ∧ y∈bad) ∨ (∃b i j,x=p (b,i) ∧ y=p (b,j)) ∨ tm y=tm x+1):
    Partial G (level_ p tm lo hi) (fun x=>decide (x∈bad)):=by
  let L:=level_ p tm lo hi
  have monot {x y:V}(le:tm x≤tm y):L x≤L y:=mono lo hi (monotone p tm inj slots le)
  have side (x y:V)(h:L x<L y)(arc:shadow G x y=true):tm y=tm x+1:=by
    have real(i j:V)(ne:L i≠L j)(raw:G i j=true):tm j=tm i+1:=by
      rcases step i j raw with ⟨bi,bj⟩|⟨b,c,d,rfl,rfl⟩|next
      · exact (ne (((middle p tm bad lo hi lh when_ off i).mpr bi).trans ((middle p tm bad lo hi lh when_ off j).mpr bj).symm)).elim
      · exact (ne (by simp [L,level_,on])).elim
      · exact next
    rcases (show G x y=true ∨ G y x=true from by simpa [shadow] using arc) with xx|yy
    · exact real x y (Nat.ne_of_lt h) xx
    · have eq:=real y x (Nat.ne_of_gt h) yy;have le:=monot (show tm y≤tm x by omega);omega
  refine ⟨?_,?_⟩
  · intro t x y z w l h q r a b
    change L x≤t at l;change t<L y at h;change L z≤t at q;change t<L w at r
    have xy:=side x y (by omega) a;have zw:=side z w (by omega) b
    have eq:tm x=tm z:=by
      rcases lt_trichotomy (tm x) (tm z) with lt_|eq|gt
      · have le:=monot (show tm y≤tm z by omega);omega
      · exact eq
      · have le:=monot (show tm w≤tm x by omega);omega
    exact ⟨inj eq,inj (by omega)⟩
  · intro j
    by_cases eq:j=lo
    · subst j
      exact Or.inr (Or.inr (fun x hx=>decide_eq_true ((middle p tm bad lo hi lh when_ off x).mp hx)))
    · left
      let j':=if j<lo then j else j+(hi-lo)
      apply (card_le_card (t:=univ.filter (fun v=>level p tm v=j')) ?_).trans (small p tm inj width j')
      intro x hx
      have at_:contract lo hi (level p tm x)=j:=(mem_filter.mp hx).2
      apply mem_filter.mpr;refine ⟨mem_univ _,?_⟩
      unfold contract at at_;dsimp [j'];split <;> omega

#print axioms middle
#print axioms structure_
end Paper7.PermissionBridgeIntervalCore
