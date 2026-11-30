import Paper7.NativeDfsRingExpression
import Paper7.NativeBinaryThresholdDigits

/-! Every physical RAM block represents an element of the actual
iterated quotient, including scratch that a caller previously used.
Only initialized input registers need a specified semantic value. -/
noncomputable section
namespace Paper7.NativeDfsRing
open NativeBinary FinitePrecision WordSimulation.MultiTape Interpreter Flat CounterCode.Stmt.Emitter
open PermissionJetRingRegisters PermissionJetProductCell PermissionCompanionCanonical PermissionCompanionPolynomial NativeFinite MainReconstruction Polynomial
open scoped Polynomial

def readBits (m:ℤ→Bool) (a w:ℕ):Word w:=
  (FiniteThreshold.number (fun i:Fin w=>m (a+i.rev.val:ℕ)):ℕ)

theorem read_bits (m:ℤ→Bool) (a w:ℕ):view m a w=encode w (readBits m a w):=by
  rw [readBits,encode_cast,number_low,view_ofFn]
  simp only [Fin.rev_rev]

def element (f:TruncatedProbeMenu.Base[X]) (hm:f.Monic) {n:ℕ} (deg:f.natDegree=n+1)
    (w ell:ℕ) (m:ℤ→Bool) (a:ℕ):AlgebraWord f w ell:=
  takeJet ell (JetEntrances.representative (fun r:Fin ell=>pack (basis f hm deg) w
    (fun i:Fin (n+1)=>readBits m (slot w a (n+1) r i) w)))

theorem decoded (f:TruncatedProbeMenu.Base[X]) (hm:f.Monic) {n:ℕ} (deg:f.natDegree=n+1)
    (w ell:ℕ) (m:ℤ→Bool) (a:ℕ):rep f hm deg m a (element f hm deg w ell m a):=by
  intro r i hr hi
  have eq:=component f hm deg (element f hm deg w ell m a) (⟨r,hr⟩:Fin ell) (⟨i,hi⟩:Fin (n+1))
  rw [element,read_take,JetEntrances.represented,coord_pack] at eq
  exact (read_bits m _ w).trans (congrArg (encode w) eq.symm)

theorem extend_state (f:TruncatedProbeMenu.Base[X]) (hm:f.Monic) {n:ℕ} (deg:f.natDegree=n+1)
    (w ell b B init:ℕ) (m:ℤ→Bool) (q:ℕ→AlgebraWord f w ell) (live:State f hm deg w ell b init m q):
    ∃s:ℕ→AlgebraWord f w ell,Prefix init s q ∧ State f hm deg w ell b B m s:=by
  let s:=fun i : ℕ => if i < init then q i else element f hm deg w ell m (place (NativeJetStore.size w ell (n+1)) b i)
  refine ⟨s,fun i hi=>if_pos hi,?_⟩
  intro i _;by_cases hi : i < init
  · simpa only [s,if_pos hi] using live i hi
  · simpa only [s,if_neg hi] using decoded f hm deg w ell m (place (NativeJetStore.size w ell (n+1)) b i)
end Paper7.NativeDfsRing
#print axioms Paper7.NativeDfsRing.extend_state
