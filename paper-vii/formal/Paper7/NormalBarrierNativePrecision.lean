import Paper7.NormalBarrierParityWindow
import Paper7.FinitePrecisionEffective

/-! A true P-bit return is interpreted through its canonical unsigned
representative, then multiplied by 2^g in the p+g-bit comparison ring.
Only its first p bits need to belong to the proven source window. -/

noncomputable section
namespace Paper7.NormalBarrier.ParityWindow
open DNNF Crossing CircuitOrdinary SourceSeats ExposureSeats NativeNetwork FinitePrecision IPPrecision Filtered Fourier
open scoped BigOperators Matrix Classical
variable {I:Type} [Fintype I] [LinearOrder I] (G:Graph I)

def expand (p g P:ℕ) (w:FinitePrecision.Word P) : FinitePrecision.Word (p+g) :=
  (2:FinitePrecision.Word (p+g))^g*(w.val:FinitePrecision.Word (p+g))

theorem shift_low {p P:ℕ} (g:ℕ) (w:FinitePrecision.Word P) (q:ℕ) (eq:(w.val:FinitePrecision.Word p)=(q:FinitePrecision.Word p)) :
    expand p g P w=(2:FinitePrecision.Word (p+g))^g*(q:FinitePrecision.Word (p+g)) := by
  have modEq : w.val≡q [MOD 2^p]:=(ZMod.natCast_eq_natCast_iff ..).mp eq
  have wide : 2^g*w.val≡2^g*q [MOD 2^(p+g)] := by
    rw [pow_add,Nat.mul_comm (2^p)]; exact modEq.mul_left' _
  simpa only [expand,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] using (ZMod.natCast_eq_natCast_iff ..).mpr wide

theorem window_nil {p a:ℕ} (within:p≤a) : (2:FinitePrecision.Word p)^a=0 := by
  change ((2:ℕ):FinitePrecision.Word p)^a=0
  rw [←Nat.cast_pow,ZMod.natCast_eq_zero_iff]
  exact pow_dvd_pow _ within

variable {k r b n P:ℕ}
  (l:V (computer G)→SourceSeats.Word (k+2) r) (c:E (computer G)→SourceSeats.Word (k+2) r)
  (slots:E (computer G)×Bool ↪ Segment k r b) (good:∀e,Core (cell (seat (slots e) 0)))
  (classes:∀e,cell (seat (slots e) 0)=originalClass (own (computer G)) l c e)
  (pol:Units slots→Bool) (g₀:Fin r) (core:∀v,l v 0=g₀) (φ:TruncatedProbeMenu.Base→+*FinitePrecision.Word P)

abbrev word (z:I→Bool) : FinitePrecision.Word P := actual (n:=n) G l c slots good classes pol g₀ z

include core φ in
theorem scaled_value (p g:ℕ) (within:p≤(k+2)+1) (hp:p≤P) (z:I→Bool) :
    expand p g P (word (n:=n) G l c slots good classes pol g₀ z)=scaled p g (quadratic G z) := by
  let q:ℕ:=if quadratic G z=0 then 0 else 1
  have low : ((word (P:=P) (n:=n) G l c slots good classes pol g₀ z).val:FinitePrecision.Word p)=(q:FinitePrecision.Word p) := by
    rw [←EffectivePrecision.narrow_val hp,word,quotient_bit (n:=n) G l c slots good classes pol g₀ core (narrow hp) φ (window_nil within)]
    by_cases eq:quadratic G z=0 <;> simp [q,eq]
  rw [shift_low g _ q low]
  by_cases eq:quadratic G z=0 <;> simp [scaled,canon,q,eq]

variable {S:Finset I} (M:Matching G S)

def physicalBox (p g:ℕ) : Matrix (Dim M.edges) (Dim M.edges) (FinitePrecision.Word (p+g)) :=
  Matrix.of fun u v=>expand p g P (word (n:=n) G l c slots good classes pol g₀
    (M.box (fun i=>decide (i∈subset u)) (fun i=>decide (i∈subset v)) false))

include core φ in
theorem source_least (p g:ℕ) (pos:0<p) (within:p≤(k+2)+1) (hp:p≤P) :
    IsLeast {w | Factors (physicalBox (P:=P) (n:=n) G l c slots good classes pol g₀ M p g) w} (budget M.edges.card p) := by
  have eq:physicalBox (P:=P) (n:=n) G l c slots good classes pol g₀ M p g=graphTable M p g := by
    ext a b
    simp only [physicalBox,graphTable,Matrix.of_apply,scaled_value G l c slots good classes pol g₀ core φ p g within hp,
      scaled,canon,graphBit,←cast_hits,ZMod.natCast_eq_zero_iff_even]
  rw [eq]
  exact graph_least M p g pos

def physicalFull (S:Finset I) (p g:ℕ) : Matrix (Cube S) (Cube ↥(Sᶜ:Finset I)) (FinitePrecision.Word (p+g)) :=
  Matrix.of fun u v=>expand p g P (word (n:=n) G l c slots good classes pol g₀ (asBool ((split S).symm (u,v))))

include core φ in
theorem source_full (S:Finset I) (p g:ℕ) (pos:0<p) (within:p≤(k+2)+1) (hp:p≤P) :
    let T:=physicalFull (P:=P) (n:=n) G l c slots good classes pol g₀ S p g
    Factors T (budget (rank (crossMap (graphMatrix G) S)) p+2) ∧
      ∀w,Factors T w→budget (rank (crossMap (graphMatrix G) S)) p≤w+2 := by
  have eq:physicalFull (P:=P) (n:=n) G l c slots good classes pol g₀ S p g=fullTable G S p g := by
    ext a b; exact scaled_value G l c slots good classes pol g₀ core φ p g within hp _
  dsimp only; rw [eq]; exact full_bounds G S p g pos

end Paper7.NormalBarrier.ParityWindow

#print axioms Paper7.NormalBarrier.ParityWindow.source_least
#print axioms Paper7.NormalBarrier.ParityWindow.source_full
