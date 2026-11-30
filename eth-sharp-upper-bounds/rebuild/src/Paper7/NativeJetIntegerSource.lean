import Paper7.NativeJetIntegerSign

/-! The only source payload is a sign bit followed by the original
binary magnitude. The unit and zero coordinate arrays are initialized
by the machine itself, for every growing monic quotient and jet order. -/
namespace Paper7.NativeJetInteger
open NativeBinary WordSimulation.MultiTape Interpreter Flat FinitePrecision PermissionJetRingRegisters
  PermissionJetProductCell NativeJetBinaryPower Polynomial
open scoped Polynomial

def unitBase (w h : ℕ):=h+1+w
def startBase (w ell e h : ℕ):=unitBase w h+size w ell e

def prepare (w ell e h : ℕ):List Row:=
  PermissionJetSeedFile.full w (ell*e) (h+1) (unitBase w h)++
    PermissionJetLinearCells.full false w (ell*e) (unitBase w h) (unitBase w h) (startBase w ell e h)

theorem prepared (f:TruncatedProbeMenu.Base[X]) (hm:f.Monic) {n:ℕ} (degree:f.natDegree=n+1)
    (w ell h : ℕ) (m : ℤ→Bool):
    let e:=n+1;let out:=rows 0 m (prepare w ell e h)
    (∀j:ℕ,j<h+1 → out j=m j) ∧ rep f hm degree out (unitBase w h) (1:AlgebraWord f w ell) ∧
      rep f hm degree out (startBase w ell e h) (0:AlgebraWord f w ell):=by
  let e:=n+1;let u:=unitBase w h;let d:=startBase w ell e h
  let mid:=rows 0 m (PermissionJetSeedFile.full w (ell*e) (h+1) u)
  have first:=PermissionJetRingOne.initialized f hm degree w ell (h+1) u m le_rfl
  have next_:=linear f hm degree false mid u u d (1:AlgebraWord f w ell) 1 le_rfl le_rfl first.2 first.2
  have oldunit:=unchanged f hm degree (1:AlgebraWord f w ell) next_.1 le_rfl first.2
  have low:h+1≤d:=by unfold d startBase unitBase;omega
  dsimp only;simp only [prepare,rows_append]
  refine ⟨fun j hj=>(next_.1 j (hj.trans_le low)).trans (first.1 j hj),oldunit,?_⟩
  simpa only [act,Bool.false_eq_true,if_false,sub_self] using next_.2

def integer (negative : Bool) (bs : List Bool):ℤ:=if negative then -(exponent bs:ℤ) else (exponent bs:ℤ)
def outputBase (w ell e h : ℕ):=pos w ell e (startBase w ell e h) h+5*size w ell e

def code_ (w ell e h : ℕ):List Row:=
  prepare w ell e h++file w ell e (unitBase w h) 1 (startBase w ell e h) h++
    finish w ell e 0 (pos w ell e (startBase w ell e h) h)

theorem output (f:TruncatedProbeMenu.Base[X]) (hm:f.Monic) {n:ℕ} (degree:f.natDegree=n+1)
    (w ell : ℕ) (negative : Bool) (bs : List Bool):
    rep f hm degree (rows 0 (NativeBinary.memory (negative::bs)) (code_ w ell (n+1) bs.length))
      (outputBase w ell (n+1) bs.length) (integer negative bs:AlgebraWord f w ell):=by
  let e:=n+1;let h:=bs.length;let u:=unitBase w h;let d:=startBase w ell e h
  let m:=NativeBinary.memory (negative::bs);let mid:=rows 0 m (prepare w ell e h)
  have first:=prepared f hm degree w ell h m
  have low:h+1≤d:=by unfold d startBase unitBase;omega
  have exp_:number (fun i=>mid (1+i:ℕ)) h=exponent bs:=by
    apply number_congr
    intro i hi
    exact (first.1 (1+i) (by omega)).trans (suffix_memory [negative] bs i)
  have scanned:=run_ f hm degree mid u 1 d h le_rfl (by omega) first.2.1 first.2.2 h le_rfl
  dsimp only at scanned
  rw [exp_] at scanned
  let p:=pos w ell e d h
  let after_:=rows 0 mid (file w ell e u 1 d h)
  have dp:d≤p:=Nat.le_add_right _ _
  have sign0:m (0:ℕ)=negative:=by
    have at_:=memory_at (negative::bs) ⟨0,by simp⟩
    exact at_
  have sign_:after_ (0:ℕ)=negative:=(scanned.1 0 (by omega)).trans ((first.1 0 (by omega)).trans sign0)
  have result_:=finished f hm degree after_ 0 p (exponent bs:AlgebraWord f w ell) (by omega) scanned.2
  dsimp only at result_
  rw [sign_] at result_
  have signed:(if negative then -(exponent bs:AlgebraWord f w ell) else (exponent bs:AlgebraWord f w ell))=
      (integer negative bs:AlgebraWord f w ell):=by cases negative <;> simp [integer]
  rw [signed] at result_
  simpa only [code_,rows_append,outputBase] using result_.2

#print axioms output
end Paper7.NativeJetInteger
