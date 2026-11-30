import Paper7.NativeJetBinaryPrint
import Paper7.RawFamilyRAMViews

/-! Arbitrary-length binary exponentiation in the actual growing ring.
The one bare source includes the exponent digits, operand coordinates
and original monic coefficients; every output word is physically printed. -/
namespace Paper7.NativeJetBinaryPower
open NativeBinary WordSimulation.MultiTape Interpreter Flat CounterCode.Stmt.Emitter FinitePrecision
  PermissionJetRingRegisters PermissionJetProductCell PermissionCompanionPolynomial Polynomial
  CircuitLanguages ReductionLanguages NativeFinite MainReconstruction PermissionCoordinateJet
open scoped Polynomial

def exponent (bs : List Bool):ℕ:=number (fun i=>NativeBinary.memory bs i) bs.length

theorem number_congr (x y : ℕ→Bool) (k : ℕ) (same : ∀i,i<k→x i=y i):number x k=number y k:=by
  induction k with
  | zero=>rfl
  | succ k ih=>rw [number,number,ih (fun i hi=>same i (by omega)),same k (by omega)]

theorem output (f:TruncatedProbeMenu.Base[X]) (hm:f.Monic) {n:ℕ} (degree:f.natDegree=n+1)
    {w ell:ℕ} (x:AlgebraWord f w ell) (bs : List Bool):
    let e:=n+1;let h:=bs.length
    let xs:=sourceFile ell (array f hm degree x) (TruncatedProbeMenu.reduce w∘coeffs (n:=n) f) bs
    let out:=rows 0 (NativeBinary.memory xs) (machineFamily.rows ![w,ell,n,h])
    rep f hm degree out (pos w ell e (unitBase w ell e h) h) (x^exponent bs):=by
  let e:=n+1;let h:=bs.length;let t:=tableBase w ell e h;let z:=zeroBase w ell e h;let d:=unitBase w ell e h
  let xs:=sourceFile ell (array f hm degree x) (TruncatedProbeMenu.reduce w∘coeffs (n:=n) f) bs
  let m:=NativeBinary.memory xs;let mid:=rows 0 m (prepare w ell n h)
  obtain ⟨old,ax,unit,tc⟩:=prepared f hm degree x bs
  have tz:t≤z:=Nat.le_add_right _ _
  have zd:z≤d:=Nat.le_add_right _ _
  have ht:h≤t:=Nat.le_add_right _ _
  have exp_:number (fun i=>mid (0+i:ℕ)) h=exponent bs:=by
    apply number_congr
    intro i hi
    simp only [Nat.zero_add]
    exact (old i hi).trans (prefix_memory bs _ i hi)
  have counted:=run_ f hm degree mid h t 0 d h x (tz.trans zd) zd (by omega) ax unit tc h le_rfl
  rw [exp_] at counted
  dsimp only
  rw [printed]
  simp only [Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,rows_append]
  exact counted.2

theorem binary_file:
    ∃D : Decider,∃out : Fin D.k,∃compute : Input→Input,∃A c : ℕ,
      Preparation.PrintsWithin D out compute (fun n=>A*(n+1)^c) ∧
      ∀(w ell n : ℕ) (f:TruncatedProbeMenu.Base[X]) (hm:f.Monic) (degree:f.natDegree=n+1)
        (x:AlgebraWord f w ell) (bs : List Bool),
        let xs:=sourceFile ell (array f hm degree x) (TruncatedProbeMenu.reduce w∘coeffs (n:=n) f) bs
        let source:=RawFamily.binarySource (by decide : 4≤252) ![w,ell,n,bs.length] xs
        let data:=NativeBinary.memory (Fields.bits (compute source))
        ∀(q : Fin ell) (i : Fin (n+1)),
          view data (RawFamily.outputBase source+
            slot w (pos w ell (n+1) (unitBase w ell (n+1) bs.length) bs.length) (n+1) q i) w=
              encode w (coord (basis f hm degree) w (readJet ell q (x^exponent bs)) i):=by
  obtain ⟨D,out,compute,A,c,printer,values⟩:=RawFamily.array_files machineFamily (by decide)
  refine ⟨D,out,compute,A,c,printer,?_⟩
  intro w ell n f hm degree x bs
  dsimp only
  intro q i
  let xs:=sourceFile ell (array f hm degree x) (TruncatedProbeMenu.reduce w∘coeffs (n:=n) f) bs
  have file_:=values ![w,ell,n,bs.length] xs
    (slot w (pos w ell (n+1) (unitBase w ell (n+1) bs.length) bs.length) (n+1) q i) w
  exact file_.trans (((output f hm degree x bs) q i q.isLt i.isLt).trans
    (congrArg (encode w) (component f hm degree _ q i)))

#print axioms output
#print axioms binary_file
end Paper7.NativeJetBinaryPower
