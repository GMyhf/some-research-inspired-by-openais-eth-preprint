import Paper7.RegionDemandD2Masks
import Paper7.RegionDemandD2Products
/-! The bare direct-leaf program on the shared stack. Both nested loops
operate on physical bit files and each vertex suspends on its own input. -/
noncomputable section
namespace Paper7.RegionHierarchy.Deployment.Demand.D2Frames
open NativeDfsControl NativeDfsControl.Files NativeDfsControl.StackFile NativeDfsControl.Routines
open NativeDfsLeaf NativeDfsLeaf.RingFiles CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open Frames Suspend
open scoped BigOperators

structure Arithmetic (ops:Fin n→Routine) (entry mask product factor vertex:Fin n) where
  init:Emitter Bare.Problem.source (fun a=>Event.advance (enter mask (false::MaskSum.state a.context_ a.s a.w a.ell a.N (MaskFile.mask a.E 0) 0)))
  outInit:ops entry=init.routine
  masks:CallSite MaskSum.Sample.start MaskSum.Sample.request MaskSum.Sample.response
    (fun v=>loopEvent mask (Mask.ended v) (Mask.item v)) product mask
  outMask:ops mask=masks.routine
  begin_:Emitter Product.Job.start (prodEvent factor)
  outProd:ops product=begin_.routine
  factors:CallSite Product.Factor.start Product.Factor.req Product.Factor.response
    (fun v=>loopEvent factor (Factor.ended v) (Factor.item v)) vertex factor
  outFactor:ops factor=factors.routine

def leafExtent (n x:ℕ):ℕ:=24000*(n+100*(x+1)^3+x+1)

def Arithmetic.work {ops:Fin n→Routine} {i j k l v:Fin n} (p:Arithmetic ops i j k l v) (m:Table ops) (L:ℕ):ℕ:=
  cost m.A m.e p.init.A p.init.e L+cost m.A m.e p.masks.A p.masks.e L+
  cost m.A m.e p.begin_.A p.begin_.e L+cost m.A m.e p.factors.A p.factors.e L

theorem cost_mono (a e b f:ℕ) {l r:ℕ} (h:l≤r):cost a e b f l≤cost a e b f r:=
  Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right h 1) _)) _)
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right h 1) _))

theorem Arithmetic.bare {ops:Fin n→Routine} {i j k l v:Fin n} (q:Arithmetic ops i j k l v) (m:Table ops)
    (a:Bare.Problem) (values:ℕ→ℕ→Element a.s a.w a.ell) (M W F height:ℕ):
    let L:=leafExtent n a.source.length;let P:=q.work m L
    L≤M→P≤W→
    (∀h<2^a.E,∀x<a.N,Run m.routine M W F height
      (enter v (pair (pair a.context_ (MaskFile.mask a.E h)) (tally x))) (block a.s a.w a.ell (values h x)))→
    Run m.routine M W ((2^a.E+1)*((a.N+1)*(6*P+F))) (height+2) (enter i a.source)
      (block a.s a.w a.ell (∑h∈Finset.range (2^a.E),Product.total 1 (values h) a.N)):=by
  dsimp only;intro space_ work_ children
  let K:=MaskSum.scale a.context_ a.s a.w a.ell a.N a.E
  let L:=leafExtent n a.source.length;let P:=q.work m L
  let B:=cost m.A m.e q.init.A q.init.e L;let C:=cost m.A m.e q.masks.A q.masks.e L
  let D:=cost m.A m.e q.begin_.A q.begin_.e L;let G:=cost m.A m.e q.factors.A q.factors.e L
  have pay:B+C+D+G=P:=rfl
  have store:L≤M:=space_;have room:P≤W:=work_
  have Kbd:K≤100*(a.source.length+1)^3:=Bare.scale_cost a
  have ip:=i.isLt;have jp:=j.isLt;have kp:=k.isLt;have lp:=l.isLt;have vp:=v.isLt
  let start:=MaskSum.state a.context_ a.s a.w a.ell a.N (MaskFile.mask a.E 0) 0
  have ss:start.length≤10*(K+1):=MaskSum.bound_state .. 
  have one:=emitted m i q.init q.outInit a L M W (by
    simp only [enter,Frames.save,List.length_cons,List.length_append,ResidueSegments.unary_length];dsimp only [L,leafExtent];omega) (by
    change (Event.advance (enter j (false::start))).code.length≤L
    simp only [Event.code,enter,Frames.save,List.length_cons,List.length_append,ResidueSegments.unary_length];dsimp only [L,leafExtent];omega)
    store (show B≤W by omega)
  let per:=(a.N+1)*(D+2*G+F)
  have prods (h:ℕ) (ok:h<2^a.E):Run m.routine M W per (height+1)
      (enter k (Product.state (pair a.context_ (MaskFile.mask a.E h)) a.s a.w a.ell 0 a.N 1))
      (block a.s a.w a.ell (Product.total 1 (values h) a.N)):=by
    let leg:=2000*(n+Product.scale (pair a.context_ (MaskFile.mask a.E h)) a.s a.w a.ell a.N+1)
    have sz:=MaskSum.bound_vertex a.context_ a.s a.w a.ell a.N a.E h
    change Product.scale (pair a.context_ (MaskFile.mask a.E h)) a.s a.w a.ell a.N+1≤3*(K+1) at sz
    have fit:leg≤L:=by dsimp only [leg,L,leafExtent];omega
    have cx:cost m.A m.e q.begin_.A q.begin_.e leg≤D:=cost_mono _ _ _ _ fit
    have dx:cost m.A m.e q.factors.A q.factors.e leg≤G:=cost_mono _ _ _ _ fit
    have rr:=Factor.any m k l v q.begin_ q.outProd q.factors q.outFactor (pair a.context_ (MaskFile.mask a.E h))
      a.s a.w a.ell a.N 1 (values h) M W F height (fit.trans store)
      (show cost m.A m.e q.begin_.A q.begin_.e leg+cost m.A m.e q.factors.A q.factors.e leg≤W by omega) (children h ok)
    exact rr.weaken (Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.add_le_add cx (Nat.mul_le_mul_left 2 dx)) _)) le_rfl
  let maskL:=900*(j.val+k.val+K+1)
  have fit:maskL≤L:=by dsimp only [maskL,L,leafExtent];omega
  have mx:cost m.A m.e q.masks.A q.masks.e maskL≤C:=cost_mono _ _ _ _ fit
  have masks:=Mask.all_ m j k q.masks q.outMask a.context_ a.s a.w a.ell a.N a.E
    (fun h=>Product.total 1 (values h) a.N) M W per (height+1) (fit.trans store) (mx.trans (by omega)) prods
  have total:=Suspend.advance one masks
  let budget:=(a.N+1)*(6*P+F)
  have boundStep:2*cost m.A m.e q.masks.A q.masks.e maskL+per≤budget:=by
    have cm:2*C≤(a.N+1)*(2*C):=Nat.le_mul_of_pos_left _ (Nat.zero_lt_succ _)
    have all_:2*C+(D+2*G+F)≤6*P+F:=by omega
    calc _≤(a.N+1)*(2*C)+(a.N+1)*(D+2*G+F):=Nat.add_le_add ((Nat.mul_le_mul_left 2 mx).trans cm) le_rfl
         _≤budget:=by rw [←Nat.mul_add];exact Nat.mul_le_mul_left _ all_
  have bp:B≤budget:=(show B≤6*P+F by omega).trans (Nat.le_mul_of_pos_left _ (Nat.zero_lt_succ _))
  apply total.weaken _ le_rfl
  change B+2^a.E*(2*cost m.A m.e q.masks.A q.masks.e maskL+per)≤(2^a.E+1)*budget
  rw [Nat.add_mul,Nat.one_mul,Nat.add_comm (_*budget) budget]
  exact Nat.add_le_add bp (Nat.mul_le_mul_left _ boundStep)

theorem Arithmetic.poly {ops:Fin n→Routine} {i j k l v:Fin n} (q:Arithmetic ops i j k l v) (m:Table ops):
    PolyBound (fun x=>leafExtent n x+q.work m (leafExtent n x)):=by
  unfold Arithmetic.work cost leafExtent
  repeat' first|exact PolyBound.identity|apply PolyBound.constant|apply PolyBound.add|apply PolyBound.mul|apply PolyBound.pow

end Paper7.RegionHierarchy.Deployment.Demand.D2Frames
#print axioms Paper7.RegionHierarchy.Deployment.Demand.D2Frames.Arithmetic.bare
#print axioms Paper7.RegionHierarchy.Deployment.Demand.D2Frames.Arithmetic.poly
