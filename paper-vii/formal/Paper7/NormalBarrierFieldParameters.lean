import Paper7.BalancedProduct
import Paper7.MainUniformSchedule
import Paper7.NativeValueChoiceBudgets

/-! The literal NB3 extension degree, including private witnesses whose
number can exceed the physical edge count. Both bounded polynomial
search size and a real printer of this public degree are derived. -/
noncomputable section
namespace Paper7.NormalBarrier.FieldParameters
open NativeDfsControl NativeDfsControl.Files NativeValueOracle
open MainUniform MainUniform.Numbers CircuitLanguages CircuitLanguages.Preparation ReductionLanguages

def degree (s w : ℕ) := max (4*Nat.clog 2 s) (max (Nat.clog 2 (2*w+1)) 2)

theorem positive (s w : ℕ) : 0<degree s w :=
  (by decide : 0<2).trans_le ((Nat.le_max_right ..).trans (Nat.le_max_right ..))

theorem field_room (s w : ℕ) : 2*w+1≤2^degree s w :=
  (Nat.le_pow_clog (by decide) _).trans (Nat.pow_le_pow_right (by decide)
    ((Nat.le_max_left ..).trans (Nat.le_max_right ..)))

theorem point_room (s w : ℕ) : 2^(4*Nat.clog 2 s)≤2^degree s w :=
  Nat.pow_le_pow_right (by decide) (Nat.le_max_left ..)

theorem candidates (s w : ℕ) : 2^degree s w≤(4*(s+w+2))^4 := by
  let B:=4*(s+w+2)
  have base:1≤B:=by dsimp [B];omega
  have big:B≤B^4:=Nat.le_self_pow (by decide) _
  have a:2^(4*Nat.clog 2 s)≤B^4 := by
    calc
      _ =(2^Nat.clog 2 s)^4 := by rw [Nat.mul_comm 4,pow_mul]
      _ ≤(2*(s+1))^4 := Nat.pow_le_pow_left (BalancedProduct.capacity s) _
      _ ≤B^4 := Nat.pow_le_pow_left (by dsimp [B];omega) _
  have b:2^Nat.clog 2 (2*w+1)≤B^4 :=
    (BalancedProduct.capacity (2*w+1)).trans ((show 2*(2*w+1+1)≤B by dsimp [B];omega).trans big)
  have c:2^2≤B^4 := (show 2^2≤B by dsimp [B];omega).trans big
  unfold degree
  rcases le_total (4*Nat.clog 2 s) (max (Nat.clog 2 (2*w+1)) 2) with left|right
  · rw [max_eq_right left]
    rcases le_total (Nat.clog 2 (2*w+1)) 2 with low|high
    · rw [max_eq_right low];exact c
    · rw [max_eq_left high];exact b
  · rw [max_eq_left right];exact a

theorem trials (s w : ℕ) : 2^(degree s w+degree s w/2)≤(4*(s+w+2))^8 := by
  calc
    _ ≤2^(degree s w+degree s w) := Nat.pow_le_pow_right (by decide) (Nat.add_le_add_left (Nat.div_le_self _ _) _)
    _ =(2^degree s w)^2 := by rw [pow_two,pow_add]
    _ ≤((4*(s+w+2))^4)^2 := Nat.pow_le_pow_left (candidates s w) _
    _ =_ := by rw [←pow_mul]

structure Input where
  s : ℕ
  w : ℕ
def Input.source (p : Input) : Word := pair (tally p.s) (tally p.w)
def Input.e (p : Input) := degree p.s p.w

theorem maximum {α : Type} {src : α→Word} {x y : α→ℕ}
    (a : Prints src (fun p=>tally (x p))) (b : Prints src (fun p=>tally (y p))) :
    Prints src (fun p=>tally (max (x p) (y p))) := by
  apply (NativeDfsLeaf.MaskFile.choose (ChoiceGrid.compare a b) b a).congr
  intro p
  by_cases h:x p≤y p <;>simp [h,max_def]

theorem logarithm {α : Type} {src : α→Word} {n : α→ℕ}
    (a : Prints src (fun p=>tally (n p))) : Prints src (fun p=>tally (Nat.clog 2 (n p))) := by
  have size:Prints src (fun p=>tally (max (n p) 1)):=maximum a (constant src (tally 1))
  have log:=Capped.totalize (Schedule.log_ src (fun p=>max (n p) 1)
    (fun p=>(by decide:0<1).trans_le (Nat.le_max_right ..)) size.computes)
  apply log.congr;intro p;apply congrArg tally
  change Nat.clog 2 (max (n p) 1)=Nat.clog 2 (n p)
  by_cases h:n p=0
  · simp [h]
  · rw [max_eq_left (show 1≤n p by omega)]

theorem degree_file : Prints Input.source (fun p=>tally p.e) := by
  have s:Prints Input.source (fun p=>tally p.s):=(copy Input.source).first
  have w:Prints Input.source (fun p=>tally p.w):=(copy Input.source).second
  have a:=Capped.totalize (mul (const Input.source 4) (logarithm s).computes)
  have count:=Capped.totalize (plus (mul (const Input.source 2) w.computes) (const Input.source 1))
  exact maximum a (maximum (logarithm count) (constant Input.source (tally 2)))

end Paper7.NormalBarrier.FieldParameters
#print axioms Paper7.NormalBarrier.FieldParameters.trials
#print axioms Paper7.NormalBarrier.FieldParameters.degree_file
