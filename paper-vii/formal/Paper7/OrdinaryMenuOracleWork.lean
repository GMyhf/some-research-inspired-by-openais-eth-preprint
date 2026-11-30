import Paper7.OrdinaryMenuOracleSubmission

/-! One full reusable ordinary operation or one actual oracle operation.
The polynomial work budget includes both the incoming and outgoing file
and every physical movement before the next dispatch. -/
namespace Paper7.OrdinaryMenuPublic.OracleHost
open WordSimulation.MultiTape CircuitLanguages CircuitLanguages.Preparation Relativized
open NativeDfsControl NativeDfsControl.Exchange Scratch.Map OracleHeader
variable (D:ReductionLanguages.Decider) (o:Fin D.k) (A:Relativized.Word→Bool)
structure Keep where
  first:Saved₁ D o
  second:Saved₂
  third:Saved₃
def home (prev:Keep D o) (x:Bits):=site D o prev.first prev.second prev.third 0 blank (record x) []
def Reaches (n:ℕ) (x y:Bits):Prop:=∀elapsed prev,∃t≤n,∃next:Keep D o,
  (device D o).execute A elapsed (home D o prev x) t=home D o next y
theorem Reaches.then_ {n m:ℕ} {x y z:Bits} (a:Reaches D o A n x y) (b:Reaches D o A m y z):
    Reaches D o A (n+m) x z:=by
  intro elapsed prev
  obtain ⟨u,hu,p,moved⟩:=a elapsed prev
  obtain ⟨v,hv,k,next⟩:=b (elapsed+u) p
  exact ⟨u+v,by omega,k,by rw [Relativized.Machine.execute_add,moved,next]⟩
theorem Reaches.mono {n m:ℕ} {x y:Bits} (a:Reaches D o A n x y) (le:n≤m):
    Reaches D o A m x y:=by
  intro elapsed prev
  obtain ⟨t,ht,z,h⟩:=a elapsed prev
  exact ⟨t,ht.trans le,z,h⟩
def charge (K T:ℕ):=256*(K+T+1)
private theorem frame_size (w:Bits):(record w).length=2*w.length+1:=by simp [record,pairs_size]
theorem work (j l bit_:Bool) (xs ys:Bits) {K T t W:ℕ}
    (call_:FileCall.Returns D o (Fields.word (true::j::l::xs)) (Fields.word (bit_::ys)) t W)
    (hin:(true::j::l::xs).length≤K) (hout:(bit_::ys).length≤K) (fee:t≤T):
    Reaches D o A (charge K T) (true::j::l::xs) (bit_::ys):=by
  intro elapsed prev
  let x:=true::j::l::xs
  let y:=bit_::ys
  obtain ⟨u,hu,first⟩:=inspect D o A elapsed prev.first prev.second prev.third true j l xs
  obtain ⟨v,hv,a,called⟩:=progressed D o A (elapsed+u) prev.first prev.second prev.third
    true (true,j,l) x y t W call_
  obtain ⟨w,hw,b,moved⟩:=exchange D o A (elapsed+(u+v)) a prev.second prev.third (record x) bit_ ys
  refine ⟨(u+v)+w,?_,⟨fun _=>false,b,prev.third⟩,?_⟩
  · change w≤sweepTime (record x) (record y)+4 at hw
    unfold sweepTime width at hw
    rw [frame_size,frame_size] at hw
    change x.length≤K at hin;change y.length≤K at hout
    have bound:max (2*x.length+1) (2*y.length+1)≤2*K+1:=max_le (by omega) (by omega)
    unfold charge;omega
  · unfold home
    rw [Relativized.Machine.execute_add,Relativized.Machine.execute_add,first]
    exact (congrArg (fun state=>(device D o).execute A (elapsed+(u+v)) state w) called).trans moved
theorem queried (data_ q:Bits) {K T t W:ℕ}
    (call_:FileCall.Returns D o (Fields.word (false::false::true::data_)) (Fields.word q) t W)
    (hin:(false::false::true::data_).length≤K) (hout:q.length≤K) (fee:t≤T):
    Reaches D o A (charge K T) (false::false::true::data_) (true::A q::true::data_):=by
  intro elapsed prev
  let x:=false::false::true::data_
  obtain ⟨u,hu,first⟩:=inspect D o A elapsed prev.first prev.second prev.third false false true data_
  obtain ⟨v,hv,a,called⟩:=progressed D o A (elapsed+u) prev.first prev.second prev.third
    false (false,false,true) x q t W call_
  obtain ⟨w,hw,c,replied⟩:=submit D o A (elapsed+(u+v)) a prev.second prev.third (true::data_) q
  refine ⟨(u+v)+w,?_,⟨fun _=>false,fun _=>false,c⟩,?_⟩
  · change x.length≤K at hin
    unfold charge;omega
  · unfold home
    rw [Relativized.Machine.execute_add,Relativized.Machine.execute_add,first]
    exact (congrArg (fun state=>(device D o).execute A (elapsed+(u+v)) state w) called).trans replied
end Paper7.OrdinaryMenuPublic.OracleHost
#print axioms Paper7.OrdinaryMenuPublic.OracleHost.work
#print axioms Paper7.OrdinaryMenuPublic.OracleHost.queried
