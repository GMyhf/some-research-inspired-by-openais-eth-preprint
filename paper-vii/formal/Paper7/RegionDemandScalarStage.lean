import Paper7.RegionDemandScalarBack
import Paper7.RegionDemandPaths
/-! The same regional dispatcher handles all one-tensor regions, irrespective
of their place in the dependency graph. Its time and frame polynomial are
chosen before the source, interface, dependency depth or child runtime. -/
noncomputable section
namespace Paper7.RegionHierarchy.Deployment.Demand.Scalar
open NativeDfsControl NativeDfsControl.Files NativeDfsControl.StackFile NativeDfsControl.Routines
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open Suspend

def Stage (R:Routine) (D:Decider) (d:Fin D.k) (A e:ℕ):Prop:=
  ∀(s:Scalar.Task) (f:s.q.x.Values) (M J W:ℕ) (T:ℕ→ℕ),s.q.x.Ground f D d M J W T→
    let P:=A*(s.q.x.limit+M+J+W+1)^e
    ∀F level:ℕ,(∀k:Key s.q.x.limit,∀edge:s.q.x.legal s.q.v k,
      Run R P P F level (Suspend.fresh (s.q.child k edge).file) (s.q.x.expected f k))→
    Run R P P (P*(1+T s.q.v+F)) (level+2) (Suspend.fresh s.q.file) (f s.q.v (Source.number s.q.pins)).file

theorem width_poly:PolyBound NativeIntegerCRT.width:=by
  have cap:PolyBound NormalBarrier.Isolation.cap:=(PolyBound.constant 16).mul ((PolyBound.identity.add (PolyBound.constant 2)).pow 2)
  exact ((cap.add (PolyBound.constant 1)).pow 2).add (PolyBound.constant 1)

set_option maxHeartbeats 1200000 in
theorem stage (D:Decider) (d:Fin D.k):∃R:Routine,∃A e:ℕ,Stage R D d A e:=by
  obtain ⟨E,B,b,enter⟩:=enter_device;obtain ⟨V,G,g,back⟩:=back_device
  obtain ⟨dr,returned⟩:=extended D d E V
  obtain ⟨H,h,outlen⟩:=computed.size_bound
  let query:=fun n:ℕ=>8*(n+1)
  let boundlen:=fun n:ℕ=>2*(query n+1)+n+2
  let head:=fun n:ℕ=>dr.A*(query n+1)^dr.e+B*(query n+1)^b
  let tail:=fun n:ℕ=>dr.A*(boundlen n+1)^dr.e+G*(boundlen n+1)^g
  let inside:=fun n:ℕ=>dr.A*(30*(n+1)+1)^dr.e
  let alloc:=fun n:ℕ=>query n+2+H*(query n+1)^h+boundlen n+(NativeIntegerCRT.width n+2)+30*(n+1)+inside n+n
  let ticks:=fun n:ℕ=>1+head n+n*((1+inside n)+(1+inside n))+(1+tail n)
  have id_:=PolyBound.identity;have one:=PolyBound.constant 1;have two:=PolyBound.constant 2
  have qq:PolyBound query:=(PolyBound.constant 8).mul (id_.add one)
  have bl:PolyBound boundlen:=(((PolyBound.constant 2).mul (qq.add one)).add id_).add two
  have hd:PolyBound head:=((PolyBound.constant dr.A).mul ((qq.add one).pow dr.e)).add ((PolyBound.constant B).mul ((qq.add one).pow b))
  have tl:PolyBound tail:=((PolyBound.constant dr.A).mul ((bl.add one).pow dr.e)).add ((PolyBound.constant G).mul ((bl.add one).pow g))
  have base:PolyBound (fun n:ℕ=>30*(n+1)):=(PolyBound.constant 30).mul (id_.add one)
  have ic:PolyBound inside:=(PolyBound.constant dr.A).mul ((base.add one).pow dr.e)
  have mem:PolyBound alloc:=(((((((qq.add two).add ((PolyBound.constant H).mul ((qq.add one).pow h))).add bl).add (width_poly.add two)).add base).add ic).add id_)
  have price:PolyBound ticks:=((one.add hd).add (id_.mul ((one.add ic).add (one.add ic)))).add (one.add tl)
  have poly:PolyBound (fun n=>alloc n+ticks n):=mem.add price
  obtain ⟨A,e,pay⟩:=poly;refine ⟨dr.device,A,e,?_⟩
  intro s f M J W T gr
  dsimp only
  intro F lev children
  let q:=s.q;let n:=q.x.limit+M+J+W;let P:=A*(n+1)^e
  let val_:=f q.v (Source.number q.pins)
  obtain ⟨size_,local_⟩:=q.ground f M J W T gr
  obtain ⟨_,a,start_,ans,uses,legal,count,area,acts⟩:=local_ s.site.assignment s.site.index
  let r:Scalar.Return:=⟨s,val_,size_⟩
  have begin_:a.source=s.site.argument:=start_
  have answer:a.reply=r.value:=ans
  have U:q.x.limit≤n:=by dsimp only [n];omega
  have file:q.file.length≤query n:=q.size.trans (Nat.mul_le_mul_left 8 (Nat.add_le_add_right U 1))
  have length:r.value.length≤M:=answer ▸ area.2.1
  have raw:r.src.length≤boundlen n:=by
    change (true::pair (true::q.file) r.value).length≤2*(query n+1)+n+2
    simp only [List.length_cons,NativeDfsLeaf.Product.pair_size];have small:M≤n:=by dsimp only [n];omega
    omega
  have max_:alloc n+ticks n≤P:=pay n
  have storage:query n+2+H*(query n+1)^h+boundlen n+(NativeIntegerCRT.width n+2)+30*(n+1)+inside n+n≤P:=
    (Nat.le_add_right _ _).trans max_
  have cost:1+head n+n*((1+inside n)+(1+inside n))+(1+tail n)≤P:=(Nat.le_add_left _ _).trans max_
  have charge₀:dr.A*(q.file.length+1)^dr.e+B*(q.file.length+1)^b≤head n:=
    Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right file 1) _))
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right file 1) _))
  obtain ⟨u,hu,go⟩:=enter s
  obtain ⟨v,hv,hit⟩:=dr.enter_ q.file (opening s) u _ go
  have headi:dr.A*(q.file.length+1)^dr.e+B*(q.file.length+1)^b≤P:=charge₀.trans (by omega)
  have frame₀:(Suspend.fresh q.file).length≤P:=by change q.file.length+2≤P;omega
  have frameE:(opening s).code.length≤P:=(outlen s).trans ((Nat.mul_le_mul_left H (Nat.pow_le_pow_left (Nat.add_le_add_right file 1) h)).trans (by omega))
  have first:=One.of_return frame₀ frameE (space_mono hit headi)
  have firstPaid:One dr.device P P (1+head n) (Suspend.fresh q.file) (opening s):=by
    apply first.weaken
    change u≤B*(q.file.length+1)^b at hu
    change v≤dr.A*(q.file.length+1)^dr.e+u at hv;omega
  have charge₁:dr.A*(r.src.length+1)^dr.e+G*(r.src.length+1)^g≤tail n:=
    Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right raw 1) _))
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right raw 1) _))
  obtain ⟨z,hz,finish⟩:=back r
  obtain ⟨w,hw,signed⟩:=returned q.file r.value (.complete val_.file) z _ finish
  have mask:NativeIntegerCRT.width q.x.limit≤NativeIntegerCRT.width n:=by
    unfold NativeIntegerCRT.width NormalBarrier.Isolation.cap;gcongr
  have sw:=q.x.file_width f q.live (Source.number q.pins)
  have frameZ:(Event.complete val_.file).code.length≤P:=by change val_.file.length+1≤P;change val_.file.length≤_ at sw;omega
  have taili:dr.A*(r.src.length+1)^dr.e+G*(r.src.length+1)^g≤P:=charge₁.trans (by omega)
  have last:=One.of_return (raw.trans (show boundlen n≤P by omega)) frameZ (space_mono signed taili)
  have lastPaid:One dr.device P P (1+tail n) r.src (.complete val_.file):=by
    apply last.weaken
    change z≤G*(r.src.length+1)^g at hz
    change w≤dr.A*(r.src.length+1)^dr.e+z at hw;omega
  have only:q.x.original.length+M≤n:=by
    have origin:q.x.original.length≤q.x.limit:=by unfold Source.limit;omega
    dsimp only [n];omega
  have frameG:30*(q.x.original.length+M+1)≤30*(n+1):=Nat.mul_le_mul_left _ (Nat.add_le_add_right only 1)
  have fd:=Nat.mul_le_mul_left dr.A (Nat.pow_le_pow_left (Nat.add_le_add_right frameG 1) dr.e)
  let localFee:=dr.A*(30*(q.x.original.length+M+1)+1)^dr.e
  have work:W≤n:=by dsimp only [n];omega
  have budget:localFee+W≤P:=by change localFee ≤ inside n at fd;omega
  have walk:=measured_dialogue dr q.x.original a (q.x.expected f) M J (T q.v) W P P F lev count area acts uses
    (frameG.trans (by omega)) budget (fun j hj=>children _ (legal j hj))
  rw [begin_,answer] at walk
  have full:=descend firstPaid walk (done lastPaid)
  apply full.weaken _ (max_le le_rfl (Nat.zero_le _))
  let C₀:=(1+inside n)+(1+inside n);let T₀:=1+T q.v+F
  have factor:1≤T₀:=by dsimp only [T₀];omega
  have J0:J≤n:=by dsimp only [n];omega
  have cpos:1≤C₀:=by dsimp only [C₀];omega
  have t0:=Nat.le_mul_of_pos_left (T q.v) (lt_of_lt_of_le Nat.zero_lt_one cpos)
  have f0:=Nat.le_mul_of_pos_left F (lt_of_lt_of_le Nat.zero_lt_one cpos)
  have step:(1+localFee+T q.v)+(1+localFee)+F≤C₀*T₀:=by
    change localFee ≤ inside n at fd;change (1+localFee+T q.v)+(1+localFee)+F≤C₀*(1+T q.v+F)
    rw [Nat.mul_add,Nat.mul_add,Nat.mul_one];dsimp only [C₀] at *;omega
  have down:=Nat.mul_le_mul J0 step
  have hpaid:=Nat.mul_le_mul_right T₀ cost
  change (1+head n+n*C₀+(1+tail n))*T₀≤P*T₀ at hpaid
  rw [Nat.add_mul,Nat.add_mul,Nat.mul_assoc n C₀ T₀] at hpaid
  have one:1+head n≤(1+head n)*T₀:=Nat.le_mul_of_pos_right _ (lt_of_lt_of_le Nat.zero_lt_one factor)
  have backp:1+tail n≤(1+tail n)*T₀:=Nat.le_mul_of_pos_right _ (lt_of_lt_of_le Nat.zero_lt_one factor)
  change 1+head n+J*((1+localFee+T q.v)+(1+localFee)+F)+(1+tail n)≤P*T₀
  omega

end Paper7.RegionHierarchy.Deployment.Demand.Scalar
#print axioms Paper7.RegionHierarchy.Deployment.Demand.Scalar.stage
