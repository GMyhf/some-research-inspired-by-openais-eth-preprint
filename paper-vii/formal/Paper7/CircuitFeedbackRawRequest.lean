import Paper7.CircuitFeedbackRawParser
import Paper7.CircuitFeedbackReplayAdapter

namespace Paper7.CircuitBlocks.Feedback.Search.Raw
open SharedCircuit TruthCNF CircuitEncoding Boundary Boundary.Source Boundary.BlockEntry NativeBinary CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open QuadraticVerifier.RankReduction.Physical QuadraticVerifier.RankReduction.Physical.GateQueries
open WordSimulation.MultiTape CounterCode.Stmt.Emitter

def cost (p:Graph w g) (o:Fin g):=w+(source p o).length

theorem dimensions (p:Graph w g) (o:Fin g) (k h:ℕ) (kb:k≤w+g) (hb:h≤w):
    let n:=cost p o;let xs:=source p o;let B:=Code.width w g
    (bare p o k h).length+w+2≤5*(n+1) ∧ (listed p o k h).length+1≤5*(n+1) ∧
      ∀j,values xs.length w g B k h j≤5*(n+1):=by
  let B:=Code.width w g;let xs:=source p o;let n:=cost p o
  have s:xs.length=g*(6+2*B)+4*B+1:=Code.size (circuit p o)
  have gt:g≤g*(6+2*B):=Nat.le_mul_of_pos_right _ (by omega)
  have full_:n=w+xs.length:=rfl
  have b:(bare p o k h).length=xs.length+B+B:=by simp [bare,B,xs,Code.field_length,Nat.add_assoc]
  have l:(listed p o k h).length=w+1+(bare p o k h).length:=by rw [listed,List.length_append,ResidueSegments.unary_length]
  refine ⟨by change _≤5*(n+1);omega,by change _≤5*(n+1);omega,?_⟩
  intro j;fin_cases j
  · change xs.length≤5*(n+1);omega
  · change w≤5*(n+1);omega
  · change g≤5*(n+1);omega
  · change B≤5*(n+1);omega
  · change k≤5*(n+1);omega
  · change h≤5*(n+1);omega

theorem printer:∃D:Decider,∃o:Fin D.k,∃A e:ℕ,∀{w g:ℕ} (p:Graph w g) (out:Fin g) (k h:ℕ),k≤w+g → h≤w →
    let s:=source p out;let v:=values s.length w g (Code.width w g) k h;let n:=A*(cost p out+1)^e
    let es:=BlockEntry.request ((NativeDfsReplayExport.Request.base 6).eval v) ((NativeDfsReplayExport.Request.number 6).eval v) (false::s)
    (∀j,v j≤n) ∧ Decoder.At D o (Fields.word (bare p out k h)) (Fields.word (Relay.binary es)) n:=by
  obtain ⟨P,a,f,A,i,run_,print_⟩:=parser
  obtain ⟨Q,b,z,B,j,fetch,field⟩:=NativeDfsReplayExport.Request.framed_printed (by decide:6≤252) [false] (Term.var 0)
  let D:=call CountCompiler.Listings.machine CountCompiler.Listings.out P;let o:=slot CountCompiler.Listings.out a
  let size_:=fun n:ℕ=>5*(n+1)
  let first_:=fun n:ℕ=>100*(size_ n)^2+1+A*(size_ n)^i
  let second:=fun n:ℕ=>size_ n+first_ n+1
  let price:=fun n:ℕ=>size_ n+(first_ n+1+B*(second n)^j)
  have psize:PolyBound size_:=(PolyBound.constant 5).mul (PolyBound.identity.add (PolyBound.constant 1))
  have pf:PolyBound first_:=((((PolyBound.constant 100).mul (psize.pow 2)).add (PolyBound.constant 1)).add ((PolyBound.constant A).mul (psize.pow i)))
  have ps:PolyBound second:=(psize.add pf).add (PolyBound.constant 1)
  obtain ⟨C,d,limit⟩:=psize.add ((pf.add (PolyBound.constant 1)).add ((PolyBound.constant B).mul (ps.pow j)))
  refine ⟨call D o Q,slot o b,C,d,?_⟩;intro w g p out k h kb hb
  let xs:=source p out;let v:=values xs.length w g (Code.width w g) k h;let n:=cost p out
  let x:=Fields.word (bare p out k h);let m:=Fields.word (listed p out k h);let y:=payload p out k h
  obtain ⟨sz,listed_,all_⟩:=dimensions p out k h kb hb
  let f0:=100*(x.1+w+2)^2+1+A*(m.1+1)^i
  have a0:f0≤first_ n:=Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left sz 2)) 1)
    (Nat.mul_le_mul_left A (Nat.pow_le_pow_left listed_ i))
  have one:=listing p out k h;have two:=run_ m;rw [show f m=y from print_ p out k h kb hb] at two
  have first:Decoder.At D o x y f0:=Decoder.thenAt one two
  have mid:=Decoder.size first
  have mcap:y.1+1≤second n:=by change (bare p out k h).length+w+2≤size_ n at sz;change (bare p out k h).length+f0≥y.1 at mid;change _≤size_ n+first_ n+1;omega
  have last_:=fetch y
  have close:=field v xs rfl
  rw [show z y=_ from close] at last_
  obtain ⟨t,clock,stopped,home,bits⟩:=Decoder.thenAt first last_
  have bcap:B*(y.1+1)^j≤B*(second n)^j:=Nat.mul_le_mul_left _ (Nat.pow_le_pow_left mcap j)
  have allpay:price n≤C*(n+1)^d:=limit n
  refine ⟨fun u=>(all_ u).trans ((Nat.le_add_right (size_ n) _).trans allpay),t,?_,stopped,home,bits⟩
  apply le_trans _ allpay
  change t≤f0+1+B*(y.1+1)^j at clock
  change t≤size_ n+(first_ n+1+B*(second n)^j);omega

end Paper7.CircuitBlocks.Feedback.Search.Raw
#print axioms Paper7.CircuitBlocks.Feedback.Search.Raw.printer

