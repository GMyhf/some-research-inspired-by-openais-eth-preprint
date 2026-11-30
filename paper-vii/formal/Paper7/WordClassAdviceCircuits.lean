import Paper7.WordClassAdviceTableau

noncomputable section
namespace Paper7.WordClass.Advice
open NativeDfsControl NativeDfsControl.Files ReductionLanguages
open WordSimulation WordSimulation.MultiTape Interpreter Flat Physical
open NormalBarrier.QuotientRecovery
attribute [local irreducible] Prints Computes
set_option maxHeartbeats 900000

def assembly (c:Block (Fin n) (Fin q)):Mutable.Assembly where
  n:=n
  arena:=n+c.gates+q
  body:=Relative.body c
  ports:=List.ofFn (fun j:Fin q=>n+c.gates+j.val)
  allocated:=by omega
  legal:=Relative.inside c
  named:=by
    intro i h
    obtain ⟨j,rfl⟩:=List.mem_ofFn.mp h
    exact Nat.add_lt_add_left j.isLt _

theorem return_output (c:Block (Fin n) (Fin q)) (x:Fin n→Bool):
    Mutable.return_ (assembly c) x=List.ofFn (c.run x):=by
  change (List.ofFn (fun j:Fin q=>n+c.gates+j.val)).map (fun i:ℕ=>rows 0 (external x) (Relative.body c) i)=_
  rw [mapOfFn]
  apply congrArg List.ofFn
  funext j
  have h:=Relative.logical_output c (external x) j
  simpa only [external_at] using h

theorem file_price (a:Mutable.Assembly):
    (Mutable.file a).length≤2*a.arena+2*(a.body.length*(2*(6*a.arena+7)+1))+a.ports.length*(2*a.arena+1)+2:=by
  have names_:=(frames_small (a.ports.map tally) a.arena (by
    intro r hr
    obtain ⟨i,hi,rfl⟩:=List.mem_map.mp hr
    simpa only [tally,List.length_replicate] using (a.named i hi).le))
  have rows_:=(frames_small (a.body.map Mutable.instruction) (6*a.arena+7) (by
    intro v hv
    obtain ⟨r,hr,rfl⟩:=List.mem_map.mp hv
    obtain ⟨l,h,d⟩:=a.legal r hr
    simp only [Mutable.instruction,NativeDfsLeaf.Product.pair_size,tally,List.length_replicate,opcodeTruth,List.length_cons,List.length_nil]
    omega))
  simp only [List.length_map] at rows_ names_
  simp only [Mutable.file,NativeDfsLeaf.Product.pair_size,tally,List.length_replicate,names]
  omega

theorem to_advice {s:α→W} {q:ℕ→ℕ} {f:(a:α)→Fin (q (s a).length)→Bool}
    (given:OutputCircuits s q f):Advised s (fun a=>List.ofFn (f a)):=by
  obtain ⟨c,small,correct⟩:=given
  let adv:=fun n=>Mutable.file (assembly (c n))
  let scale:=fun n=>n+q n+(c n).gates
  have cap (n:ℕ):(assembly (c n)).arena≤scale n:=by simp only [assembly,scale];omega
  have bs (n:ℕ):(assembly (c n)).body.length≤scale n:=by simp only [assembly,Relative.length,scale];omega
  have os (n:ℕ):(assembly (c n)).ports.length≤scale n:=by simp only [assembly,List.length_ofFn,scale];omega
  have bounded:PolyBound (fun n=>(adv n).length):=by
    have h0:PolyBound (fun n=>(assembly (c n)).arena):=small.dominated cap
    have h1:PolyBound (fun n=>(assembly (c n)).body.length):=small.dominated bs
    have h2:PolyBound (fun n=>(assembly (c n)).ports.length):=small.dominated os
    let con:=PolyBound.constant
    apply (((((con 2).mul h0).add ((con 2).mul (h1.mul (((con 2).mul (((con 6).mul h0).add (con 7))).add (con 1))))).add
      (h2.mul (((con 2).mul h0).add (con 1)))).add (con 2)).dominated
    exact fun n=>file_price _
  let job:=fun a=>({a:=assembly (c (s a).length),x:=(s a).get}:Mutable.Job)
  let start:=fun a=>Files.pair (s a) (adv (s a).length)
  have input:Prints start (Mutable.Job.start∘job):=((copy start).second.both (copy start).first).congr (by
    intro a
    change Files.pair _ (s a)=Files.pair _ (List.ofFn (s a).get)
    rw [List.ofFn_get])
  refine ⟨adv,bounded,(input.then_ (Mutable.Job.raw.reindex job)).congr ?_⟩
  intro a
  exact (return_output _ _).trans (congrArg List.ofFn (correct a))

theorem circuit_advice {s:α→W} {q:ℕ→ℕ} (size:PolyBound q) (f:(a:α)→Fin (q (s a).length)→Bool):
    OutputCircuits s q f ↔ Advised s (fun a=>List.ofFn (f a)):=⟨to_advice,of_advice size⟩

end Paper7.WordClass.Advice
#print axioms Paper7.WordClass.Advice.circuit_advice
