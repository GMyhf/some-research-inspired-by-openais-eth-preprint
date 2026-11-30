import Paper7.NativeBinaryFieldNumber
import Paper7.CircuitLanguageResidueArithmetic

/-! Compare the true value of an actual arbitrary source field with
a positive public bound, generating its binary digits internally. -/
namespace Paper7.NativePublicRange
open NativeBinary WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat
  CircuitLanguages.Preparation

def size (s:Term k):Term k:=s.plus (.constant 1)
def right (s limit cap:Term k):Term k:=ResidueDigits.place s limit cap
def left (s limit cap:Term k):Term k:=ResidueDigits.limit s limit cap
def result (s limit cap:Term k):Term k:=(left s limit cap).plus (size s)
def code (s limit field h cap:Term k):Family k:=
  .seq (ResidueDigits.code s limit cap)
    (.seq (ResidueSlices.word (size s) field h (left s limit cap))
      (lessTemplate (size s) (left s limit cap) (right s limit cap) (result s limit cap)))

theorem value (s limit field h cap:Term k) (v:Fin k→ℕ) (m:ℤ→Bool)
    (fits:field.eval v+h.eval v≤cap.eval v+1) (width:h.eval v≤s.eval v+1)
    (positive:0<limit.eval v) (small:limit.eval v<2^(s.eval v+1)):
    let out:=rows 0 m ((code s limit field h cap).rows v)
    (∀j:ℕ,j≤cap.eval v → out j=m j) ∧
      out ((result s limit cap).eval v)=decide (ResidueSlices.number m (field.eval v) (h.eval v)<limit.eval v):=by
  let m1:=rows 0 m ((ResidueDigits.code s limit cap).rows v)
  have first:=ResidueDigits.actual s limit cap v m
  have space:=ResidueDigits.space s limit cap v
  have leftA:(left s limit cap).eval v=(ResidueDigits.limit s limit cap).eval v:=rfl
  have rightA:(right s limit cap).eval v=(ResidueDigits.place s limit cap).eval v:=rfl
  have sizeA:(size s).eval v=s.eval v+1:=rfl
  have resultA:(result s limit cap).eval v=(left s limit cap).eval v+(s.eval v+1):=rfl
  have rfit:(right s limit cap).eval v+(s.eval v+1)≤(left s limit cap).eval v:=space.1
  have above:cap.eval v<(left s limit cap).eval v:=space.2
  let m2:=rows 0 m1 ((ResidueSlices.word (size s) field h (left s limit cap)).rows v)
  have loaded:=ResidueSlices.loaded (size s) field h (left s limit cap) v m1 m (cap.eval v+1)
    fits (by omega) (fun j hj=>first.2 j (by omega))
  have rightword:view m2 ((right s limit cap).eval v) (s.eval v+1)=BitStream.low (s.eval v+1) (limit.eval v) []:=by
    apply (low_at ..).mpr
    intro i
    exact (loaded.2 _ (by have:=i.isLt;omega)).trans (first.1 i (by omega))
  have leftword:view m2 ((left s limit cap).eval v) (s.eval v+1)=
      BitStream.low (s.eval v+1) (ResidueSlices.number m (field.eval v) (h.eval v)) []:=loaded.1
  have xbound:ResidueSlices.number m (field.eval v) (h.eval v)<2^(s.eval v+1):=
    (FiniteThreshold.number_lt _).trans_le (Nat.pow_le_pow_right (by decide) width)
  have compared:=less_value (s.eval v+1) ((left s limit cap).eval v) ((right s limit cap).eval v)
    ((result s limit cap).eval v) _ _ m2 (by rw [resultA]) (by rw [resultA];omega) xbound small leftword rightword
  have old:=ResidueArithmetic.less_previous (s.eval v+1) ((left s limit cap).eval v) ((right s limit cap).eval v)
    ((result s limit cap).eval v) m2 (by rw [resultA]) (by rw [resultA];omega)
  dsimp only
  simp only [code,Family.rows,rows_append,less_template,sizeA]
  refine ⟨?_,compared⟩
  intro j hj
  exact (old j (by rw [resultA];omega)).trans ((loaded.2 j (by omega)).trans (first.2 j hj))

#print axioms value
end Paper7.NativePublicRange
