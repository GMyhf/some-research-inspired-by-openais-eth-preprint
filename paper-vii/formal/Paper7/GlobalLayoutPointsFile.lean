import Paper7.NativeDfsLagrangeOutput

/-! A complete physical Lagrange file for arbitrary public, separated
points in an arbitrary declared monic unramified extension. Both
abscissae and ordinates occupy named word slots in the initial file. -/
noncomputable section
namespace Paper7.GlobalLayout.PointsFile
open NativeDfsLagrange NativeBinary FinitePrecision NativeDfsRing WordSimulation.MultiTape Interpreter Flat CounterCode.Stmt.Emitter
open PermissionJetRingRegisters PermissionJetProductCell PermissionCompanionPolynomial PermissionCoordinateInput Polynomial
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open scoped Polynomial
def tableSize (w e:ℕ):=w*(e*e*e)
def source {n w ell:ℕ} (f:TruncatedProbeMenu.Base[X]) (hm:f.Monic) (deg:f.natDegree=n+1)
    (N d:ℕ) (x y:ℕ→AlgebraWord f w ell):List Bool:=
  let e:=n+1
  PermissionCoordinateInput.table w e (PermissionJetRingRegisters.table (n:=n) f w)++
    vectors w ell e (base N) (fun i=>array f hm deg (model e w ell N d x y i))

theorem initial {n w ell:ℕ} (f:TruncatedProbeMenu.Base[X]) (hm:f.Monic) (deg:f.natDegree=n+1)
    (N d:ℕ) (x y:ℕ→AlgebraWord f w ell):
    let e:=n+1;let m:=memory (source f hm deg N d x y)
    tableHolds m e 0 (PermissionJetRingRegisters.table (n:=n) f w) ∧
      State f hm deg w ell (tableSize w e) (base N) m (model e w ell N d x y):=by
  let e:=n+1;let t:=PermissionJetRingRegisters.table (n:=n) f w;let cs:=PermissionCoordinateInput.table w e t
  let q:=model e w ell N d x y;let vs:=vectors w ell e (base N) (fun i=>array f hm deg (q i))
  let m:=memory (source f hm deg N d x y)
  have len:cs.length=tableSize w e:=(PermissionCoordinateInput.bytes ..).trans (Nat.mul_comm ..)
  obtain ⟨C,V⟩:=view_split m 0 cs vs (memory_view _)
  refine ⟨?_,?_⟩
  · intro i j k hi hj hk
    have h:=PermissionCoordinateGrid.address_lt _ _ _ _ (PermissionCoordinateGrid.address_lt _ _ _ _ hi hj) hk
    have use_:=field w (e*e*e) 0 ((i*e+j)*e+k) (fun z=>t (z/e/e) ((z/e)%e) (z%e)) m h C
    dsimp only at use_
    rw [(digits (i*e+j) k e hk).1,(digits (i*e+j) k e hk).2,(digits i j e hj).1,(digits i j e hj).2] at use_
    exact use_
  · rw [Nat.zero_add,len] at V
    intro i hi
    apply block_input f hm deg
    exact block_view w ell e (base N) (tableSize w e) _ m V i hi

def eT:Term 5:=offset (.var 2) 1
def bank:Term 5:=(Term.var 0).times ((eT.times eT).times eT)
def job:Family 5:=kernel (.var 3) (.var 4) (.var 0) (.var 1) eT (.constant 0) bank
def first:Term 5:=placeT (NativeJetStore.sizeT (.var 0) (.var 1) eT) bank
    (atT (.var 3) (.var 4) (prev (.var 3)) (offset (.var 3) 1) (.constant 1))
def length_:Term 5:=(NativeJetStore.sizeT (.var 0) (.var 1) eT).times (.var 4)
theorem ordinary:∃M:Decider,∃o:Fin M.k,∃g:Input→Input,∃C a:ℕ,PrintsWithin M o g (fun l=>C*(l+1)^a) ∧
    ∀(f:TruncatedProbeMenu.Base[X]) (hm:f.Monic) (n:ℕ) (deg:f.natDegree=n+1) (_ir:Fact (Irreducible (f.map PermissionCoordinateUnramified.red)))
      (w ell N d:ℕ) (_hw:0<w) (_hl:0<ell) (_hn:0<N) (x y:ℕ→AlgebraWord f w ell) (_sep:NativeProbes.Separated (fun i:Fin N=>x i.val)),
      let p:=NativeProbes.interpolate (fun i:Fin N=>x i.val) (fun i=>y i.val)
      Fields.bits (g (RawFamily.binarySource (by decide:5≤252) ![w,ell,n,N,d] (source f hm deg N d x y)))=
        vectors w ell (n+1) d (fun j=>array f hm deg (p.coeff j)):=by
  obtain ⟨M,o,g,C,a,fee,run_⟩:=PermissionExposedSliceFile.ordinary job (by decide) first length_
  refine ⟨M,o,g,C,a,fee,?_⟩;intro f hm n deg ir w ell N d hw hl hn x y sep
  letI:Fact (Irreducible (f.map PermissionCoordinateUnramified.red)):=ir
  let v:Fin 5→ℕ:=![w,ell,n,N,d];let m:=memory (source f hm deg N d x y)
  have init:=PointsFile.initial f hm deg N d x y
  have bk:bank.eval v=tableSize w (n+1):=by simp only [bank,Term.times_value];rfl
  have sz:(NativeJetStore.sizeT (.var 0) (.var 1) eT).eval v=NativeJetStore.size w ell (n+1):=by simp only [NativeJetStore.sizeT,Term.times_value];rfl
  have correct:=results f hm deg (.var 3) (.var 4) (.var 0) (.var 1) eT (.constant 0) bank v rfl hn hw hl x y sep m
      (by rw [bk];change 0+tableSize w (n+1)≤tableSize w (n+1);omega) init.1 (by rw [bk];exact init.2)
  apply (run_ v (source f hm deg N d x y)).trans
  let S:=NativeJetStore.size w ell (n+1);let b:=tableSize w (n+1)
  have start:first.eval v=place S b (addr N d (N-1) (N+1) 1):=by
    change bank.eval v+((NativeJetStore.sizeT (.var 0) (.var 1) eT).times _).eval v=_
    rw [bk,Term.times_value,sz,location];rfl
  have ln:length_.eval v=S*d:=by rw [length_,Term.times_value,sz];rfl
  rw [start,ln];apply NativeDfsLagrange.gather
  intro j hj
  have eq:place S b (addr N d (N-1) (N+1) 1)+S*j=place S b (addr N d (N-1) (N+1) (j+1)):=by unfold place addr;ring
  rw [eq];exact NativeJetArrayFile.represented f hm deg _ _ _ (by have h:=correct.2 j hj;rw [bk] at h;exact h)
end Paper7.GlobalLayout.PointsFile
#print axioms Paper7.GlobalLayout.PointsFile.ordinary
