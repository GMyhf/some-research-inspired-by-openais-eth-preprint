import Paper7.NormalBarrierSparseLearnBranches
import Paper7.NativeDfsStateOriginal

namespace Paper7.NormalBarrier.SparseLearner
open CircuitEncoding
open SparseRecognition (Support)

def runStep (C:Circuit (Fin w)) (k:ℕ) (s:Cursor w):Signal w:=next ⟨w,C,k,s⟩
def work (s:Cursor w):ℕ:=s.fuel*(w+3)+match s.phase with|.probe=>w+2|.pin=>(w-s.pos)+1|.confirm=>0
theorem decreases (s r:Cursor w) (b:Bool) (h:advance s b=.live r):work r<work s:=by
  cases mode:s.phase with
  | probe=>
    simp only [advance,mode] at h;split at h
    · contradiction
    · cases b <;>simp only [Bool.false_eq_true,if_false,if_true,Signal.live.injEq] at h
      · contradiction
      · subst r;by_cases z:w=0 <;>simp [work,probeStep,mode,z]
        omega
  | pin=>
    simp only [advance,mode,Signal.live.injEq] at h;subst r
    by_cases e:s.pos+1<w <;>simp [work,pinStep,mode,e]
    omega
  | confirm=>
    simp only [advance,mode] at h
    cases b with
    | false=>contradiction
    | true=>
      simp only [if_true] at h;split at h
      · contradiction
      · rename_i beyond;simp only [Signal.live.injEq] at h;subst r
        have back:(s.fuel-1+1)*(w+3)=s.fuel*(w+3):=congrArg (·*(w+3)) (by omega)
        rw [Nat.succ_mul] at back
        simp only [work,fresh,mode,Nat.add_zero];omega

inductive Path (C:Circuit (Fin w)) (k:ℕ):Cursor w→List (Cursor w)→List (Support w)→Prop where
  | last_ {s result} (hit:runStep C k s=.done_ result):Path C k s [s] result
  | step_ {s r rest result} (hit:runStep C k s=.live r) (more:Path C k r rest result):Path C k s (s::rest) result

theorem finishes (C:Circuit (Fin w)) (k:ℕ) (s:Cursor w):∃l result,Path C k s l result ∧ l.length≤work s+1:=by
  apply (measure work).wf.induction s
  intro c ih
  cases hit:runStep C k c with
  | done_ r=>exact ⟨[c],r,.last_ hit,by simp⟩
  | live r=>
    have less:=decreases c r _ hit
    obtain ⟨l,r',path,len⟩:=ih r less
    exact ⟨c::l,r',.step_ hit path,by simp only [List.length_cons];omega⟩

structure Bound (t:ℕ) (s:Cursor w):Prop where
  total:s.fuel+s.terms.length≤t
  pos:s.pos≤w
  pin:s.phase=.pin → s.pos<w
  probe:s.phase=.probe → s.pos=0
  nonzero:s.phase≠.probe → 0<s.fuel

theorem first_bound (t w:ℕ):Bound t (firstCursor w t):=⟨by simp [firstCursor,fresh],Nat.zero_le _,by intro h;contradiction,
  fun _=>rfl,by intro h;exact (h rfl).elim⟩
theorem bounded (s:Cursor w) (b:Bool) (h:Bound t s):
    match advance s b with|.live r=>Bound t r|.done_ ts=>ts.length≤t:=by
  have total:=h.total;have pos:=h.pos
  cases ph:s.phase with
  | probe=>
    have st:=h.probe ph
    by_cases f:s.fuel=0
    · simp only [advance,ph,if_pos f];omega
    · cases b with
      | false=>simp only [advance,ph,if_neg f,Bool.false_eq_true,if_false];omega
      | true=>
        simp only [advance,ph,if_neg f,if_true]
        refine ⟨total,pos,?_,fun _=>st,fun _=>by change 0<s.fuel;omega⟩
        intro isPin;by_cases z:w=0
        · simp [probeStep,z] at isPin
        · change s.pos<w;omega
  | pin=>
    have small:=h.pin ph;have nonzero:=h.nonzero (by rw [ph];decide)
    simp only [advance,ph]
    refine ⟨total,by change s.pos+1≤w;omega,?_,?_,fun _=>nonzero⟩
    · intro tag;by_cases yes:s.pos+1<w
      · exact yes
      · simp [pinStep,yes] at tag
    · intro tag;by_cases yes:s.pos+1<w <;>simp [pinStep,yes] at tag
  | confirm=>
    have nz:=h.nonzero (by rw [ph];decide)
    cases b with
    | false=>exact (by change (match advance s false with|.live r=>Bound t r|.done_ ts=>ts.length≤t);simp [advance,ph])
    | true=>
      by_cases f:s.fuel≤1
      · simp only [advance,ph,if_true,if_pos f,reported,List.length_append,List.length_singleton];omega
      · simp only [advance,ph,if_true,if_neg f]
        refine ⟨?_,Nat.zero_le _,by intro bad;contradiction,fun _=>rfl,by intro bad;exact (bad rfl).elim⟩
        change s.fuel-1+(reported s).length≤t;simp only [reported,List.length_append,List.length_singleton];omega

theorem chosen_bounds (p:Path C k s l r) (h:Bound t s): (∀c∈l,Bound t c) ∧ r.length≤t:=by
  induction p with
  | @last_ c ts fin=>
    have q:=bounded c (flag ⟨_,C,k,c⟩) h
    change (match runStep C k c with|.live z=>Bound t z|.done_ a=>a.length≤t) at q
    rw [fin] at q;exact ⟨by simpa using h,q⟩
  | @step_ c z ls ts go _ ih=>
    have q:=bounded c (flag ⟨_,C,k,c⟩) h
    change (match runStep C k c with|.live x=>Bound t x|.done_ a=>a.length≤t) at q
    rw [go] at q
    obtain ⟨rest,size⟩:=ih q
    exact ⟨by simpa only [List.forall_mem_cons] using And.intro h rest,size⟩

end Paper7.NormalBarrier.SparseLearner
#print axioms Paper7.NormalBarrier.SparseLearner.finishes
#print axioms Paper7.NormalBarrier.SparseLearner.chosen_bounds

