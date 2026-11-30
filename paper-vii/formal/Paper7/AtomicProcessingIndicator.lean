import Paper7.FinitePrecisionShiftMaximum
import Paper7.FinitePrecisionPathPrices
import Paper7.FinitePrecisionDigit

/-! Exact scalar readout when all previous registers have been discarded and
the only remaining coordinate is the integer in [0,R]. -/
namespace Paper7.AtomicProcessing
open FinitePrecision
open scoped BigOperators
open Finset

def atZero (R : ℕ) (x : UnaryBox (R+1)) : ℤ := if (x ()).val=0 then 1 else 0

theorem differences (R : ℕ) (k : UnaryBox (R+1)) :
    mixedDifference (atZero R) k = (-1)^((k ()).val) := by
  classical
  let zeroPoint : UnaryBox (R+1) := fun _ => 0
  have iff (x : UnaryBox (R+1)) : (x ()).val=0 ↔ x=zeroPoint := by
    constructor
    · intro hx; funext i; cases i; exact Fin.ext hx
    · rintro rfl; rfl
  simp [mixedDifference,atZero,iff,zeroPoint,mul_ite,differenceWeight]

theorem residue_odd (R p : ℕ) (k : UnaryBox (R+1)) :
    Odd (coefficientResidue (p+1) (atZero R) k) := by
  let m : ℤ := 2^(p+1)
  have positive : 0<m := by dsimp [m]; positivity
  have divides : (2:ℤ)∣m := dvd_pow_self 2 (by omega)
  have hfirst : (((-1:ℤ)^((k ()).val))%m) ≡ (-1)^((k ()).val) [ZMOD 2] :=
    (Int.mod_modEq _ m).of_dvd divides
  have hn : (-1:ℤ) ≡ 1 [ZMOD 2] := by decide
  have hh := hfirst.trans (by simpa only [one_pow] using hn.pow ((k ()).val))
  have hc : ((coefficientResidue (p+1) (atZero R) k : ℕ) : ℤ) =
      ((-1:ℤ)^((k ()).val))%m := by
    simp only [coefficientResidue,differences]
    exact Int.toNat_of_nonneg (Int.emod_nonneg _ positive.ne')
  have hcast : ((coefficientResidue (p+1) (atZero R) k : ℕ) : ℤ) ≡ (1:ℕ) [ZMOD (2:ℕ)] := hc ▸ hh
  exact Nat.odd_iff.mpr (Int.natCast_modEq_iff.mp hcast)

theorem terminal_price (R p : ℕ) : terminalPrice (p+1) (atZero R) = R.factorial.factorization 2 := by
  classical
  let score (k : UnaryBox (R+1)) := ((k ()).val.factorial.factorization 2)
  have locally (k : UnaryBox (R+1)) :
      (if coefficientResidue (p+1) (atZero R) k=0 then 0 else
        (factorialWeight k).factorization 2 - (coefficientResidue (p+1) (atZero R) k).factorization 2) = score k := by
    have odd := residue_odd R p k
    have hz : coefficientResidue (p+1) (atZero R) k≠0 := by obtain ⟨t,ht⟩ := odd; omega
    have hodd := Nat.factorization_eq_zero_of_not_dvd (show ¬2∣coefficientResidue (p+1) (atZero R) k from fun h => Nat.not_even_iff_odd.mpr odd (even_iff_two_dvd.mpr h))
    simp [hz,hodd,factorialWeight,score]
  rw [terminalPrice]
  simp_rw [locally]
  apply le_antisymm
  · apply Finset.sup_le; intro k _
    exact factOrder_mono (Nat.le_of_lt_succ (k ()).isLt)
  · exact (Finset.le_sup (f:=score) (Finset.mem_univ (fun _ : Unit => Fin.last R)))

theorem terminal_exact (R p : ℕ) :
    IsLeast {a | WordTerminal (p+1) a (atZero R)} (R.factorial.factorization 2) := by
  rw [←terminal_price R p]; exact least_word_terminal_exponent _ _

def zeroWord (R w : ℕ) (x : UnaryBox (R+1)) : Word w := (atZero R x : Word w)

theorem local_upper (R u w : ℕ) (bound : R<2^(u+1)) :
    Local u w (zeroWord R w) := by
  intro r last fits
  by_cases nonzero : r ()=0
  · have bound' : last ()<2 := by
      have fit := fits ()
      rw [nonzero,Nat.zero_add] at fit
      have positive : 0<2^u := by positivity
      rw [pow_succ] at bound
      nlinarith
    have he : (fun z => zeroWord R w (cellPoint u r last fits z)) =
        (fun z : ClosedBox last => (1:Word w)-((z ()).val : Word w)) := by
      funext z
      have h : (z ()).val<last ()+1 := (z ()).isLt
      have hz : (z ()).val=0 ∨ (z ()).val=1 := by omega
      rcases hz with hh|hh <;> simp [zeroWord,atZero,cellPoint,nonzero,hh]
    rw [he]
    simpa only [Int.cast_one] using (WordGate.constant (side:=fun i => last i+1) w 1).sub (WordGate.input w ())
  · have he : (fun z => zeroWord R w (cellPoint u r last fits z)) =
        (fun _ : ClosedBox last => (0:Word w)) := by
      funext z; simp [zeroWord,atZero,cellPoint,nonzero]
    rw [he]; simpa only [Int.cast_zero] using WordGate.constant (side:=fun i => last i+1) w 0

theorem local_lower (R u p : ℕ) (h : Local u (p+1) (zeroWord R (p+1))) : R<2^(u+1) := by
  by_contra! bad
  let r : Unit→ℕ := fun _=>0
  let last : Unit→ℕ := fun _=>2
  have fits : Fits (fun _ : Unit => R+1) u r last := by
    intro _; simpa [r,last,pow_succ,Nat.lt_succ_iff] using bad
  let x : ClosedBox last := fun _=>0
  let y : ClosedBox last := fun _=>Fin.last 2
  let proj := narrow (show 1≤p+1 by omega)
  have localOne : Local u 1 (fun z => proj (zeroWord R (p+1) z)) :=
    fun r last fit => (h r last fit).project _
  have same (i : Unit) : ((x i).val : Word 1) = ((y i).val : Word 1) := by
    change (0 : ZMod 2) = (2:ZMod 2); decide
  have hpair := local_cell_agreement localOne r last fits x y same
  have impossible : (1:Word 1) = 0 := by
    simpa [x,y,r,last,cellPoint,zeroWord,atZero,proj] using hpair
  exact (by decide : (1:Word 1)≠0) impossible

theorem indicator_depth (R p : ℕ) : precisionDepth (p+1) (zeroWord R (p+1))=Nat.log 2 R := by
  apply le_antisymm
  · apply (precisionDepth_le_iff ..).mpr
    exact local_upper _ _ _ (Nat.lt_pow_succ_log_self (by decide) _)
  · by_cases e : R=0
    · simp [e]
    have h := local_lower R _ p ((precisionDepth_le_iff ..).mp le_rfl)
    exact Nat.le_of_lt_succ ((Nat.log_lt_iff_lt_pow (by decide : 1<2) e).mpr h)

end Paper7.AtomicProcessing
