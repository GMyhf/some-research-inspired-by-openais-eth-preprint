import Paper7.CircuitBlocksD2BatchEnvelope

namespace Paper7.CircuitBlocks.Boundary.Monomial.Batch
open NativeBinary NativePhysicalSlots.Stream NativePhysicalSlots.File CircuitLanguages CircuitLanguages.Preparation
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Public
open Emit

def nextHeader (a b:Term k):Term k:=a.plus (succT b)
def secondHeader (a:Term k):Term (k+1):=nextHeader a.up index
def thirdHeader (a:Term k):Term (k+2):=secondHeader (secondHeader a)
def suffix (a:Term k):Term (k+3):=secondHeader (thirdHeader a)
def triple (N a:Term k) (f:Plan (k+3)):Plan k:=
  bindUnary N a (bindUnary N.up (secondHeader a) (bindUnary N.up.up (thirdHeader a) f))

theorem step_of (a:Term k) (z:Fin k→ℕ) (u:ℕ):(secondHeader a).eval (extend z u)=a.eval z+(u+1):=by
  change a.up.eval (extend z u)+(index.eval (extend z u)+1)=_
  rw [Term.lifted,index_value]

theorem envelope_parts (m:ℤ→Bool) (a B n v:ℕ) (xs:List Bool) (stored:view m a (envelope B n v xs).length=envelope B n v xs):
    ResidueHeaders.Header m a B ∧ ResidueHeaders.Header m (a+(B+1)) n ∧
    ResidueHeaders.Header m (a+(B+1)+(n+1)) v ∧ view m (a+(B+1)+(n+1)+(v+1)) xs.length=xs:=by
  let ls:List (List Bool):=[Fields.unary B,Fields.unary n,Fields.unary v,xs]
  have shape:ls.flatten=envelope B n v xs:=by simp [ls,envelope]
  have all_:=ResidueSegments.separated m a ls (by rw [shape];exact stored)
  simpa only [ls,List.map_cons,List.map_nil,ResidueSegments.parts,List.cons.injEq,and_true,ResidueSegments.unary_length,ResidueHeaders.Header] using all_

theorem group_value (N a:Term k) (f:Plan (k+3)) (z:Fin k→ℕ) (m:ℤ→Bool) (cap U B n v:ℕ) (xs:List Bool)
    (stored:view m (a.eval z) (envelope B n v xs).length=envelope B n v xs)
    (fits:a.eval z+(envelope B n v xs).length≤N.eval z) (size:N.eval z+1≤U) (space:N.eval z+N.eval z<cap):
    text_ U m cap (triple N a f) z=text_ U m cap f (extend (extend (extend z B) n) v):=by
  let e:=extend z B;let h:=extend e n
  have bp:B≤N.eval z ∧ n≤N.eval z ∧ v≤N.eval z ∧ a.eval z+(B+1)+(n+1)≤N.eval z:=by
    simp only [envelope,List.length_append,ResidueSegments.unary_length] at fits;omega
  obtain ⟨hb,hn,hv,_⟩:=envelope_parts m (a.eval z) B n v xs stored
  have sec:(secondHeader a).eval e=a.eval z+(B+1):=step_of ..
  have third:(thirdHeader a).eval h=a.eval z+(B+1)+(n+1):=by rw [thirdHeader,step_of,sec]
  rw [triple,unary_bind _ _ _ _ _ _ _ _ hb bp.1 size (by omega)]
  rw [unary_bind _ _ _ _ _ _ _ n (sec ▸ hn) (by rw [Term.lifted];omega) (by rwa [Term.lifted]) (by rw [sec,Term.lifted];omega)]
  exact unary_bind _ _ _ _ _ _ _ v (third ▸ hv) (by rw [Term.lifted,Term.lifted];omega)
    (by rwa [Term.lifted,Term.lifted]) (by rw [third,Term.lifted,Term.lifted];omega)

theorem suffix_value (a:Term k) (z:Fin k→ℕ) (B n v:ℕ):
    (suffix a).eval (extend (extend (extend z B) n) v)=a.eval z+(B+1)+(n+1)+(v+1):=by
  rw [suffix,step_of,thirdHeader,step_of,step_of]

end Paper7.CircuitBlocks.Boundary.Monomial.Batch
#print axioms Paper7.CircuitBlocks.Boundary.Monomial.Batch.group_value

