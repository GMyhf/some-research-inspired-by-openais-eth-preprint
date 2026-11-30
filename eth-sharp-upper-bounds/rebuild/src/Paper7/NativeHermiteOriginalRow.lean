import Paper7.NativeHermiteMeshScaled
import Paper7.NativeHermiteMeshWeight
import Paper7.NativeGraphVertexFile

/-! End-to-end ordinary origin-row generator for an original active
node. Neither the mesh, the powers, the multiplicities nor either
integer of the fraction is supplied on the input. -/
noncomputable section
namespace Paper7.NativeHermiteMachine.Mesh
open NativeDfsSchedule.Point.Menu NativeMesh HermiteEmitter NativeBinary FinitePrecision Coefficients
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages WordSimulation.MultiTape CounterCode.Stmt.Emitter

theorem pair_bound (h:ℕ) (t:Points a u) (j:Fin (count h t)):
    let W:=outputWidth (2^(a+1)) (h*u) a*count h t;let f:=pair h t j.val
    2*f.1.natAbs<2^W ∧ 2*f.2.natAbs<2^W:=by
  let Q:=2^(a+1);let H:=h*u;let ns:=atFin Q (orderAt a u h);let xs:=atFin Q (coord a);let i:=number t
  let m:=count h t;let W:=outputWidth Q H a*m
  have ni:ns i=m:=chosen_order h t
  let l:Fin (ns i):=⟨j.val,ni ▸ j.isLt⟩
  have B:=magnitude xs ns i (fun q=>bounded_order a u h q.val) a (fun q=>grid_height a q.val q.isLt) l
  change |(emit xs ns i j.val).1|≤_ ∧ |(emit xs ns i j.val).2|≤_ at B
  rw [show emit xs ns i j.val=pair h t j.val from emitted h t j.val] at B
  let v:=heightExponent Q H a
  have length_:v+2≤W:=Nat.le_mul_of_pos_right (outputWidth Q H a) ((Nat.zero_le _).trans_lt j.isLt)
  have digits (z:ℤ) (small:|z|≤(2:ℤ)^v):2*z.natAbs<2^W:=by
    have r:z.natAbs≤2^v:=by exact_mod_cast ((Int.natCast_natAbs z) ▸ small:((z.natAbs:ℕ):ℤ)≤2^v)
    have pos:=Nat.two_pow_pos v
    apply lt_of_lt_of_le _ (Nat.pow_le_pow_right (by decide:0<2) length_)
    rw [pow_succ,pow_succ];omega
  exact ⟨digits _ B.1,digits _ B.2⟩

theorem original:∃D:Decider,∃o:Fin D.k,∃f:Input→Input,∃A e:ℕ,PrintsWithin D o f (fun N=>A*(N+1)^e) ∧
    ∀(v:Fin 8→ℕ) (raw:List Bool),0<v 4→v 4≤v 3→NativePrinted.leafThreshold (v 3) (v 3/v 4).log2<v 0→0<(v 3/v 4).log2→
    ∀t:Points (NativePrinted.exponent (v 3/v 4).log2 (v 5)) (NativePrinted.levels (v 3/v 4).log2 (v 5)),v 6=t.val.val→
    ∀j:Fin (count (height (v 0) (NativePrinted.levels (v 3/v 4).log2 (v 5))) t),v 7=j.val→
    let a:=NativePrinted.exponent (v 3/v 4).log2 (v 5);let u:=NativePrinted.levels (v 3/v 4).log2 (v 5);let h:=height (v 0) u
    let W:=outputWidth (2^(a+1)) (h*u) a*count h t;let k:=(a+1)*j.val;let p:=pair h t j.val
    let ys:=Fields.bits (f (RawFamily.binarySource (by decide:8≤252) v raw))
    ys=encode W (p.1:Word W)++encode (W+k) ((p.2*2^k:ℤ):Word (W+k)) ∧
    let num:=readSigned W (ys.take W);let den:=readSigned (W+k) (ys.drop W)
    num=p.1 ∧ den=p.2*2^k ∧ den≠0 ∧ NativeBudget.activeRow (v 0) t j=(num:ℚ)/den:=by
  obtain ⟨P,p,f,A,b,first_,params⟩:=scheduled
  obtain ⟨Q,q,g,B,c,second_,mesh⟩:=source_file
  obtain ⟨S,s,r,C,d,third_,write⟩:=scaled_file
  obtain ⟨A₀,b₀,pq⟩:=NativeGraphProgram.composed first_ second_
  obtain ⟨D₀,d₀,all_⟩:=NativeGraphProgram.composed pq third_
  refine ⟨_,_,_,D₀,d₀,all_,?_⟩;intro v raw pos live act large t at_ j deriv a u h W k p ys
  let F:=2^(a+1);let H:=h*u;let i:=number t;let ns:=orderAt a u h
  have ni:ns i.val=count h t:=chosen_order h t
  let jj:Fin (ns i.val):=⟨j.val,by rw [ni];exact j.isLt⟩
  have positive:0<count h t:=(Nat.zero_le _).trans_lt j.isLt
  have result_:=write F H a (coord a) ns i jj (fun n _=>bounded_order a u h n) (grid_height a)
  have val_:emit (atFin F (coord a)) (atFin F ns) i jj.val=p:=emitted h t j.val
  let WW:=outputWidth F H a*ns i.val
  have width_:WW=W:=congrArg (outputWidth F H a*·) ni
  have originalBits:Fields.bits (r (source F H a (coord a) ns i.val j.val))=
      encode WW (p.1:Word WW)++encode (WW+k) ((p.2*2^k:ℤ):Word (WW+k)):=by
    let vals:=fun (z:ℤ×ℤ)=>encode WW (z.1:Word WW)++encode (WW+k) ((z.2*2^k:ℤ):Word (WW+k))
    exact result_.trans (congrArg vals val_)
  have f_:ys=encode W (p.1:Word W)++encode (W+k) ((p.2*2^k:ℤ):Word (W+k)):=by
    change Fields.bits (r (g (f _)))=_
    rw [params v raw pos live act large t at_,deriv,mesh a u h t j.val positive]
    exact originalBits.trans (congrArg (fun b=>encode b (p.1:Word b)++encode (b+k) ((p.2*2^k:ℤ):Word (b+k))) width_)
  refine ⟨f_,?_⟩
  have halves (x y:List Bool) (n:x.length=W):(x++y).take W=x ∧ (x++y).drop W=y:=⟨List.take_left' n,List.drop_left' n⟩
  obtain ⟨lo,hi⟩:=halves (encode W (p.1:Word W)) (encode (W+k) ((p.2*2^k:ℤ):Word (W+k))) (encode_length ..)
  obtain ⟨ni_,di_⟩:=pair_bound h t j
  have dw:=centered_shift p.2 W k di_
  rw [shifted] at dw
  rw [f_,lo,hi,read_word W p.1 ni_,dw]
  exact ⟨rfl,rfl,original_row (v 0) t j⟩
end Paper7.NativeHermiteMachine.Mesh
#print axioms Paper7.NativeHermiteMachine.Mesh.original
