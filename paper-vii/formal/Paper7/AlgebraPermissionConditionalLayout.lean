import Paper7.AlgebraPermissionConditionalWords
import Paper7.AlgebraPermissionSecretSurvivors
import Paper7.AlgebraTwoPrinted

/-! Conditional covariance for the actual two layouts returned on a
realizable transcript. The stronger 37 times population bound is obtained
from the printed copy count and the original CNF literal costs. -/

namespace Paper7.PermissionConditionalLayout

open Finset Filter SourceUnions PhysicalCells OccurrenceCycle DefinitionalCNF CNFCloning OrdinaryPermissions
  HeavyWords TwoLayouts TwoPrinted CopyCuts RouteBias MainAverage
open scoped BigOperators Classical Topology

theorem copies (N : ℕ) (large : 500000 ≤ Nat.clog 2 N) :
    360000*(Nat.clog 2 N+1)+36 ≤ printedK N := by
  let x := Real.logb 2 (N+2:ℕ)
  let L : ℝ := Nat.clog 2 N
  have x0 : 0≤x := Real.logb_nonneg (by norm_num) (by exact_mod_cast (show 1≤N+2 by omega))
  have lo : Nat.clog 2 N ≤ ⌈x⌉₊ := by
    dsimp [x]
    rw [←show ((2:ℕ):ℝ)=(2:ℝ) from rfl,Real.natCeil_logb_natCast]
    exact Nat.clog_mono_right _ (by omega)
  have a : L ≤ (⌈x⌉₊:ℝ) := by dsimp only [L]; exact_mod_cast lo
  have top := Nat.ceil_lt_add_one x0
  have big : (500000:ℝ)≤L := by dsimp only [L]; exact_mod_cast large
  have sq : (L-1)^2 ≤ x^2 := (sq_le_sq₀ (by linarith) x0).mpr (by linarith)
  have size : 360000*(L+1)+36 ≤ x^2 := by nlinarith only [sq,big,sq_nonneg (L-500000)]
  have e := size.trans (Nat.le_ceil (x^2))
  change 360000*(L+1)+36 ≤ (printedK N:ℝ) at e
  dsimp only [L] at e
  exact_mod_cast e

theorem strong {N : ℕ} (root : Fin N) (seed : Pins N → Bool) (large : 500000 ≤ Nat.clog 2 N)
    (two : 2≤N) : 4*lengthSum (Host root seed) ≤ 37*Fintype.card (Ports N) := by
  have rel : (N+1)^2≤10*(N*(N-1)) := by
    have e : N-1+1=N := by omega
    have f : N-2+2=N := by omega
    nlinarith only [two,e,f,Nat.zero_le ((N-1)*(N-2)),sq_nonneg (N-2:ℤ)]
  have form := physical_size root seed
  have base := base_cost root
  have pop := pin_dimension (N:=N) (K:=printedK N)
  have edges := edge_dimension (N:=N)
  have g := Nat.mul_le_mul_right (Nat.clog 2 N+1) rel
  have more := Nat.mul_le_mul_left (N*(N-1)) (copies N large)
  change 4*lengthSum (F root seed) ≤ 37 * PhysicalCells.P (N:=N) (K:=printedK N)
  rw [edges] at pop form
  rw [pop] at form ⊢
  nlinarith only [form,base,g,more]

variable {N u v : ℕ} {A : Type} [Fintype A] [DecidableEq A] [Nonempty A]
  {root : Fin N} {seed : Pins N→Bool} (g : Layouts u v A root seed)

theorem owner_bound (large : 500000≤Nat.clog 2 N) (two : 2≤N)
    (main : MainLoad g) (Δ : ℕ) (room : 2*(cellCount v)^2*Δ≤wires root seed) (collision : Collision g Δ) :
    (∀ w, Fintype.card A^(u+1)*size (mainOwner g) w ≤ 19*Fintype.card (Ports N)) ∧
    (∀ w, 64^(v+1)*size (appendixOwner g) w ≤ 37*Fintype.card (Ports N)) := by
  have density := strong root seed large two
  have act := live_load g Δ room collision
  constructor
  · intro w
    have full (w y : Word u A) : (Fintype.card (Word u A))^2 * size (mainCell g) (w,y) ≤ 2*lengthSum (Host root seed) := by
      simpa only [Fintype.card_fun,Fintype.card_fin] using main w y
    have h := CellOwnership.marginal (inPos root seed) (mainCell g) (mainOwner g) (fun _=>rfl) _ full w
    rw [Fintype.card_fun,Fintype.card_fin] at h
    omega
  · intro w
    have full (w y : Word v (Fin 64)) : (Fintype.card (Word v (Fin 64)))^2*size (liveCell g) (w,y) ≤ 2*wires root seed := by
      simpa only [Fintype.card_fun,Fintype.card_fin] using act w y
    have h := CellOwnership.marginal (inWire root seed) (liveCell g) (appendixOwner g) (fun _=>rfl) _ full w
    have sz : wires root seed = lengthSum (Host root seed)*2 := by
      rw [wires,Fintype.card_prod,Fintype.card_bool,positions]
    rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,sz] at h
    omega

theorem conditional (large : 500000≤Nat.clog 2 N) (two : 2≤N) (many : 22≤Fintype.card A)
    (main : MainLoad g) (Δ : ℕ) (room : 2*(cellCount v)^2*Δ≤wires root seed) (collision : Collision g Δ)
    (S : Finset (Ports N)) [Nonempty S] (mass : 99*Fintype.card (Ports N)≤100*S.card) :
    ∃ U : Fin (u+1)→Finset A, ∃ V : Fin (v+1)→Finset (Fin 64), ∃ b : S→ℚ,
      (∀ p, |b p|≤1) ∧ ∀ q, 3*CommonBias.scale (RouteBias.width q)/1600 ≤
        |mean (fun e:S=>b e*PairBias.centered (fun z:S=>cut (mainOwner g) (appendixOwner g) U V q z.val) e)| := by
  obtain ⟨l,r⟩ := owner_bound g large two main Δ room collision
  exact PermissionConditionalWords.joined S (mainOwner g) (appendixOwner g) mass l
    (by simpa only [Fintype.card_fin] using r) many (by decide)

#print axioms strong
#print axioms owner_bound
#print axioms conditional

end Paper7.PermissionConditionalLayout
