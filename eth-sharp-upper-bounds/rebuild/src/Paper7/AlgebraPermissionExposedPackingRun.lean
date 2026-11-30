import Paper7.AlgebraPermissionExposedPackingUpdate

/-! The physical schema fills the chronological table from the
original endpoint payload. Every class, column, and threshold can be
read in the one terminal RAM of a fixed three-counter program. -/
namespace Paper7.PermissionExposedPackingRun
open PermissionExposedFirstFit PermissionExposedPackingBits PermissionExposedPackingCode
  PermissionExposedPackingReads PermissionExposedGrid4
open WordSimulation.MultiTape CounterCode.Stmt.Emitter BooleanTree Interpreter
open scoped Matrix
def lengthT:Term 3:=.var 0
def binsT:Term 3:=.var 1
def capT:Term 3:=.var 2
def startT:Term 3:=((Term.constant 2).times lengthT).times binsT
def g:Grid 3:=⟨startT,lengthT,binsT.plus (.constant 2),binsT,capT⟩
def P:Params (Term 7):=⟨.constant 0,lift4 startT,lift4 binsT,lift4 capT,timeT 3⟩
def expr:=body P (levelT 3) (colT 3) (lastT 3)
def stopT:Term 3:=startT.plus (lengthT.times ((binsT.plus (.constant 2)).times (binsT.times capT)))
def family:Family 3:=(table g expr).compile stopT

theorem args (v:Fin 3→ℕ) (i h c t:ℕ):
    pvals P (env v i h c t)=⟨0,2*v 0*v 1,v 1,v 2,i⟩:=by
  obtain ⟨I,_,_,_⟩:=selection v i h c t
  simp only [P,pvals,Params.map,Term.eval,lifted,I,startT,Term.times_value,lengthT,binsT,capT]

theorem computed (v:Fin 3→ℕ) {q:ℕ} [NeZero q] (n R:ℕ) (nums:v 0=n ∧ v 1=q ∧ v 2=R)
    (es:ℕ→Pair q) (m:ℤ→Bool) (reserve:2≤R) (src:∀i<n,Source 0 i es m)
    (space:∀i<n,∃u,fits R (state R es i) (es i) u):
    let base:=2*n*q
    let s:=rows 0 m (family.rows v)
    (∀i<n,∀h<q+2,∀c:Fin q,∀t<R,s (place base q R i h c t)=values R es i h c.val t) ∧
      agree base s m:=by
  obtain ⟨vn,vq,vR⟩:=nums
  let b:=2*n*q
  let ref_:=model m b R es
  have start_:g.base.eval v=b:=by simp only [g,startT,Term.times_value,Term.eval,lengthT,binsT,vn,vq,b]
  have ticks:g.times.eval v=n:=vn
  have levels:g.levels.eval v=q+2:=by change v 1+2=q+2;rw [vq]
  have cols:g.cols.eval v=q:=vq
  have width:g.width.eval v=R:=vR
  have cap_:g.base.eval v+g.times.eval v*(g.levels.eval v*(g.cols.eval v*g.width.eval v))≤stopT.eval v:=by simp only [g,stopT,Term.plus,Term.eval,Bin.eval,Term.times_value,le_refl]
  have seed:agree (g.base.eval v) m ref_:=start_.symm ▸ prior m b R es
  have whole:=memory g expr v stopT m ref_ cap_ seed (by
    intro i hi h hh c hc t ht
    rw [ticks] at hi;rw [levels] at hh;rw [cols] at hc;rw [width] at ht
    rw [start_,levels,cols,width]
    let col:Fin q:=⟨c,hc⟩
    have sp:pvals P (env v i h c t)=⟨0,b,q,R,i⟩:=by rw [args,vn,vq,vR]
    have fit_:0+(2*i+2)*q≤b:=by
      have sm:2*i+2≤2*n:=by omega
      simpa only [Nat.zero_add] using Nat.mul_le_mul_right q sm
    obtain ⟨_,hv,cv,tv⟩:=selection v i h c t
    have result_:=PermissionExposedPackingUpdate.all_cells P (env v i h c t) 0 b R i sp es m reserve fit_ (src i hi) (space i hi) h hh col t ht
      (levelT 3) (colT 3) (lastT 3) hv cv tv
    exact ⟨result_.1,result_.2.trans (cell m b R es i h col t hh ht).symm⟩)
  rw [start_,ticks,levels,cols,width] at whole
  have inside (i h c t:ℕ) (hi:i<n) (hh:h<q+2) (hc:c<q) (ht:t<R):place b q R i h c t<b+n*((q+2)*(q*R)):=by
    have fact:=Cuboid.inside b n (q+2) (q*R) i h (c*R+t) hi hh (PermissionExposedPackingBits.offset_lt q R c t hc ht)
    simpa only [place,index,Cuboid.index,Nat.add_assoc] using fact
  constructor
  · intro i hi h hh c t ht
    exact (whole _ (inside _ _ _ _ hi hh c.isLt ht)).trans (cell m b R es i h c t hh ht)
  · intro j hj;exact (whole _ (hj.trans_le (Nat.le_add_right ..))).trans (prior m b R es _ hj).symm

#print axioms computed
end Paper7.PermissionExposedPackingRun
