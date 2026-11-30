import Paper7.RegionRamReader
/-! Uniform real local clock for an arbitrary interface. The second
evaluation establishes feasibility in the current bank. Its potentially
bank-dependent polynomial constants disappear by deterministic replay. -/
noncomputable section
namespace Paper7.RegionHierarchy.Deployment.Demand.RamFrames
open NativeDfsControl NativeDfsControl.Files NativeDfsControl.StackFile NativeDfsControl.Routines

theorem Restriction.include_step {s p:Port} (sub:Restriction s p) {R:Routine} {M W:ℕ} {q:Word} {e:Event}
    (a:Legal s R M W q e):Legal p R M W q e ∧ time p R W q e≤time s R W q e:=by
  have step:=sub.project (realized s a.2.2);exact ⟨⟨a.1,a.2.1,_,step⟩,time_le p step⟩

theorem Restriction.include_trace {s p:Port} (sub:Restriction s p) {R:Routine} {M W:ℕ} {q y:Word}
    (a:Evaluation (Legal s R M W) q y):∃b:Evaluation (Legal p R M W) q y,bill p R W b≤bill s R W a ∧ b.depth≤a.depth:=by
  induction a with
  | returned h=>obtain ⟨st,t⟩:=sub.include_step h;exact ⟨.returned st,Nat.add_le_add_left t 1,le_rfl⟩
  | advanced h _ ih=>
    obtain ⟨c,ct,cd⟩:=ih;obtain ⟨st,t⟩:=sub.include_step h
    exact ⟨.advanced st c,Nat.add_le_add (Nat.add_le_add_left t 1) ct,cd⟩
  | descended h _ _ il ir=>
    obtain ⟨l,lt,ld⟩:=il;obtain ⟨r,rt,rd⟩:=ir;obtain ⟨st,t⟩:=sub.include_step h
    exact ⟨.descended st l r,Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_left t 1) lt) rt,max_le_max (Nat.add_le_add_right ld _) rd⟩

theorem Restriction.include_run {s p:Port} (sub:Restriction s p) {R:Routine} {M W K d:ℕ} {q y:Word}
    (h:Run s R M W K d q y):Run p R M W K d q y:=by
  obtain ⟨a,t,d⟩:=h;obtain ⟨b,bt,bd⟩:=sub.include_trace a;exact ⟨b,bt.trans t,bd.trans d⟩

end Paper7.RegionHierarchy.Deployment.Demand.RamFrames
namespace Paper7.RegionHierarchy.Deployment.Demand.RamEngine
open NativeDfsControl NativeDfsControl.Files NativeDfsControl.StackFile NativeDfsControl.Routines
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages Frames

def extent {D:Decider} {d:Fin D.k} (c:Core D d) (r:Reader c.load) (U:ℕ):ℕ:=
  let n:=8*(U+1);let x:=c.load+n+2
  x+(NativeIntegerCRT.width U+2)+(1+c.H*(n+1)^c.h+r.A*(x+1)^r.e)

theorem polynomial {D:Decider} {d:Fin D.k} (c:Core D d) (r:Reader c.load):PolyBound (extent c r):=by
  let n:=fun U:ℕ=>8*(U+1);let x:=fun U:ℕ=>c.load+n U+2
  have id_:=PolyBound.identity;have one:=PolyBound.constant 1;have two:=PolyBound.constant 2
  have len:PolyBound n:=(PolyBound.constant 8).mul (id_.add one)
  have src:PolyBound x:=((PolyBound.constant c.load).add len).add two
  have cap:PolyBound NormalBarrier.Isolation.cap:=(PolyBound.constant 16).mul ((id_.add two).pow 2)
  have w:PolyBound NativeIntegerCRT.width:=((cap.add one).pow 2).add one
  have tg:PolyBound (fun U=>c.H*(n U+1)^c.h):=(PolyBound.constant c.H).mul ((len.add one).pow c.h)
  have rd:PolyBound (fun U=>r.A*(x U+1)^r.e):=(PolyBound.constant r.A).mul ((src.add one).pow r.e)
  exact (src.add (w.add two)).add ((one.add tg).add rd)

theorem request {D:Decider} {d:Fin D.k} (c:Core D d) (r:Reader c.load)
    (p:RamFrames.Port) (charge:∀a y,p.charge a y=r.fee a) (area:∀a y,p.area a y=r.fee a)
    (q:Demand.Query) (f:q.x.Values) (X F:ℕ) (fr:extent c r q.x.limit≤X) (fee:extent c r q.x.limit≤F)
    (permits:p.accepts (enter c.load q.file) (f q.v (Source.number q.pins)).file):
    RamFrames.Run p c.op X X F 0 (enter c.load q.file) (f q.v (Source.number q.pins)).file:=by
  let a:=q.file;let src:=enter c.load a;let out:=(f q.v (Source.number q.pins)).file
  let n:=8*(q.x.limit+1);let x:=c.load+n+2;let P:=c.H*(a.length+1)^c.h
  have raw:a.length≤n:=q.size
  have bytes:src.length≤x:=by simp only [src,enter,save,List.length_cons,List.length_append,ResidueSegments.unary_length];dsimp only [x];omega
  have signed_:out.length≤NativeIntegerCRT.width q.x.limit+1:=q.x.file_width f q.live _
  have msg:(Event.complete out).code.length≤NativeIntegerCRT.width q.x.limit+2:=by change out.length+1≤_;omega
  have esc:P≤c.H*(n+1)^c.h:=Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right raw 1) _)
  have cost:r.fee src≤r.A*(x+1)^r.e:=Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right bytes 1) _)
  change x+(NativeIntegerCRT.width q.x.limit+2)+(1+c.H*(n+1)^c.h+r.A*(x+1)^r.e)≤X at fr
  change x+(NativeIntegerCRT.width q.x.limit+2)+(1+c.H*(n+1)^c.h+r.A*(x+1)^r.e)≤F at fee
  obtain ⟨u,hu,mark⟩:=c.escape a
  change u≤P at hu
  have one:=RamFrames.One.read p (R:=c.op) (M:=X) (W:=X) (q:=src) (y:=out)
    (by omega) (by omega) (space_mono mark (show P≤X by omega)) permits (by rw [area];omega)
  apply RamFrames.done p (RamFrames.One.weaken p one _)
  rw [charge];omega

theorem local_solve {D:Decider} {d:Fin D.k} (c:Core D d) (r:Reader c.load) (z:Reference D d):
    ∃A e K:ℕ,∀(q:Demand.Query) (f:q.x.Values) (M J W:ℕ) (T:ℕ→ℕ) (m:Tables.Memory),
    q.x.Ground f D d M J W T→
    (∀k:Key q.x.limit,∀_h:q.x.legal q.v k,Ram.Slot m q.x.limit k.vertex k.ports (q.x.expected f k))→
    let P:=A*(q.x.limit+M+J+W+1)^e
    RamFrames.Run (r.port m (Ram.cells q.x)) c.op P P (2^Dynamic.toll K (q.x.region q.v)*(P*(1+T q.v))) (q.x.limit+9)
      (enter c.start q.file) (f q.v (Source.number q.pins)).file:=by
  obtain ⟨B,b,K,uniform⟩:=c.row_ (z.port r)
  obtain ⟨H,h,read_⟩:=polynomial c r
  let base:=fun n:ℕ=>B*(n+1)^b;let lookup:=fun n:ℕ=>H*(n+1)^h
  have pp:PolyBound (fun n=>base n*(1+lookup n)+base n+lookup n):=by
    dsimp only [base,lookup];repeat' first|exact PolyBound.identity|apply PolyBound.constant|apply PolyBound.add|apply PolyBound.mul|apply PolyBound.pow
  obtain ⟨A,e,pay⟩:=pp;refine ⟨A,e,K,?_⟩
  intro q f M J W T m gr filled
  let N:=q.x.limit+M+J+W;let P:=A*(N+1)^e;let F:=lookup N;let B₀:=base N
  let p:=z.port r;let s:=joint z r m (Ram.cells q.x)
  have size:q.x.limit≤N:=by dsimp only [N];omega
  have fee:extent c r q.x.limit≤F:=(read_ _).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right size 1) _))
  have cap:B₀*(1+F)+B₀+F≤P:=pay N
  have visit (k:Key q.x.limit) (edge:q.x.legal q.v k) (X:ℕ) (space_:F≤X):
      RamFrames.Run s c.op X X F 0 (enter c.load (q.child k edge).file) (q.x.expected f k):=by
    let v:=q.child k edge
    obtain ⟨t,w,out⟩:=z.correct v f M J W T gr
    have truth:Truth z c.load (enter c.load v.file) (q.x.expected f k):=⟨v.file,rfl,t,w,out⟩
    have actual:=ready_read r m v f (filled k edge)
    exact request c r s (fun _ _=>rfl) (fun _ _=>rfl) v f X F (fee.trans space_) fee ⟨truth,actual⟩
  have rel:RamFrames.Restriction s p:=restrict z r m _
  have fast:=uniform q f M J W T gr P F 0 (show B₀≤P by omega)
    (fun k edge=>rel.include_run (visit k edge P (by omega)))
  obtain ⟨V,v,K',restricted⟩:=c.row_ s
  let G:=V*(N+1)^v+F
  have feasible:=restricted q f M J W T gr G F 0 (Nat.le_add_right ..)
    (fun k edge=>visit k edge G (Nat.le_add_left ..))
  have replay:=rel.run (truthful z r) fast feasible
  have actual:RamFrames.Restriction s (r.port m (Ram.cells q.x)):=⟨fun _ _ h=>h.2,rfl,rfl⟩
  apply RamFrames.Run.weaken _ (actual.include_run replay) _ (by omega)
  apply Nat.mul_le_mul_left
  change B₀*(1+T q.v+F)≤P*(1+T q.v)
  have saved:B₀*(1+F)≤P:=by omega
  have work:=Nat.mul_le_mul_right (T q.v) (show B₀≤P by omega)
  calc B₀*(1+T q.v+F)=B₀*(1+F)+B₀*T q.v:=by ring
       _≤P+P*T q.v:=Nat.add_le_add saved work
       _=P*(1+T q.v):=by ring

end Paper7.RegionHierarchy.Deployment.Demand.RamEngine
#print axioms Paper7.RegionHierarchy.Deployment.Demand.RamEngine.local_solve
