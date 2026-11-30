import Paper7.NativePhysicalStreamFile
import Paper7.NativeGraphRawFrame
import Paper7.NativePhysicalObservations
import Paper7.NativeGraphOriginalSource

/-! The original file contains E, the two vertex counts and the number
of coordinates. A fixed machine derives both compact pointer widths
and the actual radix-64 word count and preserves every original edge
and both port signs. -/
namespace Paper7.NativeGraphMeasure
open NativeGraphLabels NativePhysicalSlots.Packing NativeGraphTrial NativePhysicalSlots.File NativePhysicalSlots.Stream
open NativeBinary WordSimulation.MultiTape CounterCode.Stmt.Emitter Public Interpreter Flat
open PermissionBareRecordRelation PermissionExposedPublicPowers CircuitLanguages CircuitLanguages.Preparation ReductionLanguages

def budget (q:Fin 4→Term k):Term k:=
  ((((((q 0).plus (q 1)).plus (q 2)).plus (q 3)).plus (.constant 64)).plus
    ((q 0).times (((q 1).plus (q 2)).plus (.constant 2))))
def sum_ (E V B a:ℕ):=E+V+B+a+64+E*(V+B+2)
theorem budget_ (q:Fin 4→Term k) (v:Fin k→ℕ):(budget q).eval v=sum_ ((q 0).eval v) ((q 1).eval v) ((q 2).eval v) ((q 3).eval v):=by
  simp only [budget,sum_,Term.plus,Term.times_value,Term.eval,Bin.eval]

def values (E V B a:ℕ):Fin 4→ℕ:=![E,V,B,a]
def widths (E V B a:ℕ):Fin 7→ℕ:=extend (extend (extend (values E V B a) V.size) B.size) (W a)
def limit:Term 4:=budget Term.var
def recordLength:Term 7:=(Term.var 0).times (((Term.var 4).plus (.var 5)).plus (.constant 2))
def result:Plan 7:=NativeGraphFrame.frame (by decide:7≤252) (fun i=>NativeGraphFrame.unary (by decide) i (.var i)) (interval (.constant 0) recordLength)
def powWidth:Term 4:=(Term.constant 6).times (.var 3)
def script:Plan 4:=chooseWidth limit limit (.var 1)
  (chooseWidth limit.up limit.up (Term.var (k:=4) 2).up
    (choosePower limit.up.up limit.up.up powWidth.up.up result))

theorem vals (v:Fin 7→ℕ) (eq:v=widths E V B a):
    v 0=E ∧ v 1=V ∧ v 2=B ∧ v 3=a ∧ v 4=V.size ∧ v 5=B.size ∧ v 6=W a:=by subst v;exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem output:∃D:Decider,∃o:Fin D.k,∃f:Input→Input,∃A e:ℕ,PrintsWithin D o f (fun l=>A*(l+1)^e) ∧
    ∀E V B a (x:Fin E→Fin V) (y:Fin E→Fin B) (Y X:Fin E→Bool),W a≤E+1 →
    f (RawFamily.binarySource (by decide:4≤252) (values E V B a) (rawEdges x y Y X))=
      RawFamily.binarySource (by decide:7≤252) (widths E V B a) (rawEdges x y Y X):=by
  obtain ⟨D,o,f,A,e,time,prints⟩:=physical (by decide:4≤252) (PermissionExposedPublicPowers.family limit limit) script limit (top limit limit)
  refine ⟨D,o,f,A,e,time,?_⟩;intro E V B a x y Y X enough
  let v:=values E V B a;let z:=widths E V B a;let U:=sum_ E V B a;let raw:=rawEdges x y Y X
  let m:=rows 0 (memory raw) ((PermissionExposedPublicPowers.family limit limit).rows v);let cap:=(top limit limit).eval v
  have lim:limit.eval v=U:=budget_ ..
  have zero:0<U:=by unfold U sum_;omega
  have hrow:E*(V.size+B.size+2)≤E*(V+B+2):=Nat.mul_le_mul_left _ (by
    have h:V.size≤V:=Nat.size_le.mpr Nat.lt_two_pow_self
    have q:B.size≤B:=Nat.size_le.mpr Nat.lt_two_pow_self
    omega)
  have size:raw.length≤U:=by dsimp only [raw];rw [raw_size];unfold U sum_;omega
  have nz:W a=2^(6*a):=(pow_mul (2:ℕ) 6 a).symm
  have words_:W a<U:=by unfold U sum_;omega
  have ve:V<U:=by unfold U sum_;omega
  have be:B<U:=by unfold U sum_;omega
  obtain ⟨grid,saved⟩:=power_grid limit limit v (memory raw)
  have state:=prints v raw (lim ▸ zero)
  let inn:=choosePower limit.up.up limit.up.up powWidth.up.up result
  let middle:=chooseWidth limit.up limit.up (Term.var (k:=4) 2).up inn
  have one:=choose_width limit limit (.var 1) middle v m cap grid (by change V<_ ;rw [lim];exact ve)
  have two:=choose_width limit.up limit.up (Term.var (k:=4) 2).up inn (extend v V.size) m cap (by simpa only [Term.lifted] using grid)
    (by rw [Term.lifted,Term.lifted,lim];exact be)
  have pw:powWidth.eval v=6*a:=by rw [powWidth,Term.times_value];rfl
  have val:=choose_power limit.up.up limit.up.up powWidth.up.up result (extend (extend v V.size) B.size) m cap
    (by simpa only [Term.lifted] using grid) (by simp only [Term.lifted,pw,lim];exact (Nat.lt_two_pow_self (n:=6*a)).le.trans (nz ▸ words_.le))
    (by simp only [Term.lifted,pw,lim];exact nz ▸ words_)
  have conclusion:text_ U m cap script v=text_ U m cap result z:=by
    change text_ (limit.eval v) m cap script v=_ at one
    simp only [Term.lifted,lim] at two val one
    rw [pw,←nz] at val;exact one.trans (two.trans val)
  have sizes:∀i,z i≤U:=by
    have vz:V.size≤V:=Nat.size_le.mpr Nat.lt_two_pow_self
    have bz:B.size≤B:=Nat.size_le.mpr Nat.lt_two_pow_self
    intro j;fin_cases j
    · change E≤U;unfold U sum_;omega
    · exact ve.le
    · exact be.le
    · change a≤U;unfold U sum_;omega
    · exact vz.trans ve.le
    · exact bz.trans be.le
    · exact words_.le
  have bv:recordLength.eval z=raw.length:=by dsimp only [raw];rw [recordLength,Term.times_value,raw_size];rfl
  have bound:U≤cap:=by change U≤limit.eval v+((inc limit).times (inc limit)).eval v;rw [lim];omega
  have data:view m 0 raw.length=raw:=by
    apply (view_congr m (memory raw) 0 raw.length (fun j hj=>saved _ (by rw [lim];omega))).trans
    exact memory_view raw
  have payload:=interval_ (.constant 0) recordLength U z m cap (bv ▸ size)
    (by rw [bv];change 0+raw.length≤cap;omega)
  have bytes:=NativeGraphFrame.framed (by decide:7≤252) Term.var (interval (.constant 0) recordLength) z m cap U sizes
  rw [payload,bv] at bytes
  change _=Fields.bits (RawFamily.binarySource _ z (view m 0 raw.length)) at bytes
  rw [data] at bytes;rw [lim] at state
  exact (Fields.word_bits _).symm.trans ((congrArg Fields.word (state.trans (conclusion.trans bytes))).trans (Fields.word_bits _))

end Paper7.NativeGraphMeasure
#print axioms Paper7.NativeGraphMeasure.output
