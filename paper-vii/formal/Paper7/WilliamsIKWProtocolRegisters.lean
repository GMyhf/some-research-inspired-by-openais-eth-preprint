import Paper7.WilliamsIKWProtocolResponseMachine
import Paper7.WilliamsIKWProtocolStages

/-! One fixed resource formula supplies the short response width, the wide
ordinary verification width and the horizon. It covers all forged short
words and all challenges at every Q. -/
noncomputable section
namespace Paper7.WilliamsIKW.SumCheck.Registers
open NativeDfsControl NativeDfsControl.Files NativeValueOracle MainUniform MainUniform.Numbers CircuitLanguages
open Precision
def coordinate (R Q:ℕ) := R+Q+1
def height (R Q:ℕ) := R*(3*(coordinate R Q+2)+1)+R
def M (R Q:ℕ) := height R Q+2
def H (R Q:ℕ) := Precision.evalBits R (coordinate R Q) (M R Q)+(R+1)*(R*(R+1))+height R Q+3
def W (R Q:ℕ) := H R Q+2
theorem le_short (R Q:ℕ) : coordinate R Q≤M R Q+Q := by
  have h:R≤height R Q:=Nat.le_add_left ..
  unfold coordinate M; omega
theorem short_room (R Q:ℕ) : R<2^(M R Q) := by
  apply Nat.lt_two_pow_self.trans_le
  apply Nat.pow_le_pow_right Nat.zero_lt_two
  unfold M height;omega
theorem challenge_room (R Q:ℕ) (positive:0<R) : Q≤2^M R Q := by
  have h : 3*(coordinate R Q+2)+1≤R*(3*(coordinate R Q+2)+1) := Nat.le_mul_of_pos_left _ positive
  have cap : Q≤M R Q := by unfold coordinate at h;unfold M height coordinate;omega
  exact cap.trans Nat.lt_two_pow_self.le
theorem wide_room (R Q:ℕ) : M R Q≤H R Q := by unfold M H;omega
theorem grid_room (R Q:ℕ) : R≤coordinate R Q := by unfold coordinate;omega
theorem grid_word (R Q:ℕ) : R<2^W R Q := (short_room R Q).trans_le
  (Nat.pow_le_pow_right Nat.zero_lt_two ((wide_room R Q).trans (Nat.le_add_right ..)))
theorem evaluation_room (R Q:ℕ) : Precision.evalBits R (coordinate R Q) (M R Q)+1≤H R Q := by unfold H;omega
theorem coordinate_ (R Q:ℕ) (z:Fin Q) : Fits (z.val:ℤ) (coordinate R Q) := by
  apply (ofNat_ z.val).more;unfold coordinate; have:=z.isLt;omega
theorem segment (R Q:ℕ) (s:List (Fin Q)) : ∀z∈Stages.points s, Fits z (coordinate R Q) := by
  intro z h; obtain ⟨a,_,rfl⟩:=List.mem_map.mp h;exact coordinate_ R Q a
theorem from_bit {w:ℕ} {b:Bool}:Fits (bit b) w := bit_ b w
theorem at_expression (J:CNFPad.Job) (R Q:ℕ) (rows:J.m≤R) (pre:List ℤ)
    (small:∀a∈pre,Fits a (coordinate R Q)) : Fits ((Compact.expr J).at_ pre) (R*(3*(coordinate R Q+2)+1)) :=
  (Precision.cnf Fin.val J.F pre _ small J.three).more (Nat.mul_le_mul_right _ rows)
theorem total_ (J:CNFPad.Job) (R Q:ℕ) (rows:J.m≤R) (k:ℕ) (remaining:k≤R) (pre:List ℤ)
    (small:∀a∈pre,Fits a (coordinate R Q)) : Fits (total (Compact.expr J) pre k) (height R Q) := by
  apply (Precision.summed k (R*(3*(coordinate R Q+2)+1)) _ _).more (Nat.add_le_add_left remaining _)
  intro bs;apply at_expression J R Q rows;intro a inside
  rcases List.mem_append.mp inside with old|last
  · exact small a old
  · obtain ⟨b,_,rfl⟩:=List.mem_map.mp last;exact from_bit
theorem final_ (J:CNFPad.Job) (R Q:ℕ) (rows:J.m≤R) (pre:List ℤ)
    (small:∀a∈pre,Fits a (coordinate R Q)) : Fits (Grid.scale R*(Compact.expr J).at_ pre) (H R Q) := by
  apply (Precision.prod_ (Precision.scale R) (at_expression J R Q rows pre small)).more
  unfold H height;omega
theorem reply (code:Files.Word) (R Q k:ℕ) (pre:List ℤ) (z:ℤ) (small:Fits z (coordinate R Q)) :
    Fits (Grid.value (Responses.answers code R (M R Q) k pre) z) (Precision.evalBits R (coordinate R Q) (M R Q)) :=
  Precision.value _ z _ _ (fun _=>WordBits.bounded _) small (grid_room R Q)
theorem readings (J:CNFPad.Job) (R Q:ℕ) (fits:J.n≤R) (bounded:J.n≤(CNFPad.raw J).length)
    (rows:J.m≤R) (C:CircuitEncoding.Circuit (Fin (Responses.arity R (M R Q))))
    (yes:∀a:Responses.Argument R (M R Q),C.eval a.pins=WordBits.digit (M R Q)
      (total (Compact.expr J) a.pre a.k) a.b) (k:ℕ) (pre:List ℤ) (time:pre.length+1+k=R)
    (seen:∀a∈pre,Fits a (coordinate R Q)) :
    Responses.answers (CircuitLanguages.Preparation.ExplicitFile.word C) R (M R Q) k pre=Grid.readings R (Compact.expr J) k pre := by
  let p:Responses.Base:=⟨J,R,M R Q,Nat.succ_pos _,bounded,fits⟩
  funext j
  have size_:(pre++[Grid.point j]).length+k=R:=by simpa only [List.length_append,List.length_singleton] using time
  apply Responses.good p C yes _ _ size_ (height R Q) rfl
  apply total_ J R Q rows _ (by omega)
  intro a h;rcases List.mem_append.mp h with old|last
  · exact seen a old
  · rw [List.mem_singleton.mp last];exact (ofNat_ j.val).more ((Nat.le_of_lt_succ j.isLt).trans (grid_room ..))
end Paper7.WilliamsIKW.SumCheck.Registers
#print axioms Paper7.WilliamsIKW.SumCheck.Registers.final_
#print axioms Paper7.WilliamsIKW.SumCheck.Registers.reply
#print axioms Paper7.WilliamsIKW.SumCheck.Registers.readings
