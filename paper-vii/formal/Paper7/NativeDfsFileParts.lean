import Paper7.CircuitBlocksBoundaryHeaderRead
import Paper7.NativeDfsNamedBundle

/-! Parse nested caller/response files by measuring their actual
self-delimiting unary header. Each derived range names only bytes
present in that same file, including all zero data bits. -/
noncomputable section
namespace Paper7.NativeDfsControl.Parts
open NativeBinary NativePhysicalSlots.File NativePhysicalSlots.Stream NativeGraphQuery
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Public
open CircuitBlocks.Boundary.Emit CircuitLanguages CircuitLanguages.Preparation Relativized

structure Span (k:ℕ) where
  start:Term k
  size:Term k

structure Has (s:Span k) (v:Fin k→ℕ) (m:ℤ→Bool) (C:ℕ) (x:List Bool):Prop where
  length_:s.size.eval v=x.length
  room:s.start.eval v+x.length≤C
  view_:view m (s.start.eval v) x.length=x

def Span.up (s:Span k):Span (k+1):=⟨s.start.up,s.size.up⟩
def Span.take (s:Span k) (n:Term k):Span k:=⟨s.start,n⟩
def Span.drop (s:Span k) (n:Term k):Span k:=⟨s.start.plus n,s.size.minus n⟩
def Span.copy_ (s:Span k):Plan k:=interval s.start s.size

theorem Has.lift {s:Span k} {v:Fin k→ℕ} {m:ℤ→Bool} {C:ℕ} {xs:List Bool}
    (h:Has s v m C xs) (j:ℕ):Has s.up (extend v j) m C xs:=by
  refine ⟨?_,?_,?_⟩ <;>simpa only [Span.up,Term.lifted] using (by first|exact h.length_|exact h.room|exact h.view_)

theorem Has.split {s:Span k} {v:Fin k→ℕ} {m:ℤ→Bool} {C:ℕ} {xs ys:List Bool}
    (h:Has s v m C (xs++ys)) (n:Term k) (measured:n.eval v=xs.length):
    Has (s.take n) v m C xs ∧ Has (s.drop n) v m C ys:=by
  obtain ⟨u,w⟩:=view_split m (s.start.eval v) xs ys h.view_
  have total:=h.length_;have fits:=h.room
  rw [List.length_append] at total fits
  refine ⟨⟨measured,by change s.start.eval v+xs.length≤C;omega,u⟩,⟨?_,?_,?_⟩⟩
  · change s.size.eval v-n.eval v=ys.length;rw [total,measured];omega
  · change s.start.eval v+n.eval v+ys.length≤C;rw [measured];omega
  · change view m (s.start.eval v+n.eval v) ys.length=ys;rw [measured];exact w

theorem Has.copied {s:Span k} {v:Fin k→ℕ} {m:ℤ→Bool} {C:ℕ} {xs:List Bool}
    (h:Has s v m C xs) (U:ℕ) (room:xs.length≤U):text_ U m C s.copy_ v=xs:=by
  change text_ U m C (interval s.start s.size) v=_
  rw [interval_ _ _ _ _ _ _ (h.length_ ▸ room) (h.length_ ▸ h.room),h.length_];exact h.view_

def consumed {k}:Term (k+1):=index.plus (.constant 1)
def rest (s:Span k):Span (k+1):=s.up.drop consumed
def first (s:Span k):Span (k+1):=(rest s).take index
def second (s:Span k):Span (k+1):=(rest s).drop index
def tagged (s:Span k) (p:Plan (k+1)):Plan k:=bindUnary s.size s.start p

theorem read_unary {s:Span k} {v:Fin k→ℕ} {m:ℤ→Bool} {C:ℕ} {n:ℕ} {xs:List Bool}
    (h:Has s v m C (Fields.unary n++xs)) (U:ℕ) (budget:s.size.eval v+1≤U)
    (clear:s.start.eval v+s.size.eval v<C) (p:Plan (k+1)):
    text_ U m C (tagged s p) v=text_ U m C p (extend v n) ∧ Has (rest s) (extend v n) m C xs:=by
  have length_:(Fields.unary n).length=n+1:=ResidueSegments.unary_length n
  have measured:consumed.eval (extend v n)=(Fields.unary n).length:=by change index.eval (extend v n)+1=_;rw [index_value,length_]
  obtain ⟨head,tail⟩:=(h.lift n).split consumed measured
  have header_:ResidueHeaders.Header m (s.start.eval v) n:=by
    change view m (s.start.eval v) (n+1)=Fields.unary n
    simpa only [Span.take,Span.up,Term.lifted,length_] using head.view_
  refine ⟨unary_bind s.size s.start p v m C U n header_ ?_ budget clear,tail⟩
  rw [h.length_,List.length_append,length_];omega

theorem read_pair {s:Span k} {v:Fin k→ℕ} {m:ℤ→Bool} {C:ℕ} {x y:List Bool}
    (h:Has s v m C (Counter.Tagged.pairWord x y)) (U:ℕ) (budget:s.size.eval v+1≤U)
    (clear:s.start.eval v+s.size.eval v<C) (p:Plan (k+1)):
    text_ U m C (tagged s p) v=text_ U m C p (extend v x.length) ∧
    Has (first s) (extend v x.length) m C x ∧ Has (second s) (extend v x.length) m C y:=by
  obtain ⟨read_,tail⟩:=read_unary (show Has s v m C (Fields.unary x.length++(x++y)) from h)
    U budget clear p
  exact ⟨read_,tail.split index (index_value ..)⟩

end Paper7.NativeDfsControl.Parts
#print axioms Paper7.NativeDfsControl.Parts.read_pair
