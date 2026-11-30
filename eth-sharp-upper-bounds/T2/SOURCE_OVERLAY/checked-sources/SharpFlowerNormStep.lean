import SharpFlowerSingleFilter

noncomputable section
namespace ETHSharpOuter.SparseDfs.Flower
open Paper7 Paper7.NativeDfsControl Paper7.NativeDfsControl.Files
open Paper7.NativeDfsControl.Exchange.Controller
open Paper7.CircuitLanguages Paper7.CircuitLanguages.Preparation Paper7.ReductionLanguages
open Paper7.NativeDfsLeaf.MaskFile (choose)

structure NormStep where
  q : AbsorbQuery
  tail_ : List (Finset (Fin q.n))
  acc : List (Finset (Fin q.n))

def normState {n : ℕ} (all_ todo acc : List (Finset (Fin n))) (j : ℕ) : Word :=
  pair (records all_) (pair (records todo) (pair (tally j) (records acc)))

def NormStep.input (z : NormStep) : Word :=
  false::normState z.q.rows (z.q.test::z.tail_) z.acc z.q.j
def NormStep.new (z : NormStep) := if z.q.hit z.q.rows.length then z.acc else z.q.test::z.acc
def NormStep.output (z : NormStep) : Word :=
  z.tail_.isEmpty::normState z.q.rows z.tail_ z.new (z.q.j+1)

private theorem zero_hit (q : AbsorbQuery) : q.hit 0=false := by
  classical
  apply Bool.eq_false_iff.mpr
  intro yes
  change decide (q.found 0)=true at yes
  obtain ⟨i,_,h,_⟩ := of_decide_eq_true yes
  omega

private theorem normRequest :
    Prints NormStep.input (fun z=>z.q.live 0) := by
  let s := NormStep.input
  have r : Prints s (fun z=>pair (records z.q.rows)
      (pair (pair (bits z.q.test) (records z.tail_)) (pair (tally z.q.j) (records z.acc)))) := dropOne _ _
  have p := r.second.first.first.both ((constant s (tally 0)).both
    (r.second.second.first.both (r.first.both (constant s [false]))))
  exact p.congr (fun z=>by simp [AbsorbQuery.live,blockState,zero_hit])

private theorem normReturn :
    Prints (fun z : NormStep=>pair (z.q.live z.q.rows.length) z.input) NormStep.output := by
  let s := fun z : NormStep=>pair (z.q.live z.q.rows.length) z.input
  have l : Prints s (fun z=>z.q.live z.q.rows.length) := fst_ _ _
  have r : Prints s (fun z=>pair (records z.q.rows)
      (pair (pair (bits z.q.test) (records z.tail_)) (pair (tally z.q.j) (records z.acc)))) :=
    (snd_ _ _).then_ (dropOne _ _)
  have finished : Prints s (fun z=>[z.q.hit z.q.rows.length]) := l.second.second.second.second
  have todo := r.second.first.second
  have flag : Prints s (fun z=>[z.tail_.isEmpty]) := by
    apply (todo.ifEmpty (constant s [true]) (constant s [false])).congr
    intro z
    cases z.tail_ with
    | nil=>rfl
    | cons C q=>
      change (if (Fields.unary (bits C).length ++ (bits C ++ records q)).length=0 then [true] else [false]) = _
      simp [Fields.unary]
  have old := r.second.second.second
  have new_ : Prints s (fun z=>records z.new) := by
    apply (choose finished old (r.second.first.first.both old)).congr
    intro z
    cases h : z.q.hit z.q.rows.length <;> simp [NormStep.new,h,records]
  exact flag.append (r.first.both (todo.both (r.second.second.first.successor.both new_)))

/-- One actual normalized-state transition, powered by the complete
candidate-vs-original-row scan. The removal bit is computed on tape. -/
theorem actual_norm_step :
    ∃ Z : Decider, ∃ o : Fin Z.k, ∃ C c A a K e : ℕ, ∀ z : NormStep,
      let G := C*(z.input.length+(z.q.live z.q.rows.length).length+1)^c
      let F := K*((z.q.live 0).length+(z.q.live z.q.rows.length).length+1)^e
      let T := fun i=>A*((false::z.q.live i).length+1)^a
      ∃ t≤G+F+spent z.q.live T z.q.rows.length,
        FileCall.Returns Z o (Fields.word z.input) (Fields.word z.output) t
          (G+max F (spaceAt z.q.live T z.q.rows.length)) := by
  obtain ⟨D,d,A,a,K,e,r⟩ := actual_single_filter
  obtain ⟨Z,o,C,c,k⟩ := callback normRequest normReturn D d
  refine ⟨Z,o,C,c,A,a,K,e,?_⟩
  intro z
  obtain ⟨t,ht,ret⟩ := r z.q
  obtain ⟨u,hu,out⟩ := k z t _ ret
  exact ⟨u,by omega,out⟩

#print axioms actual_norm_step
end ETHSharpOuter.SparseDfs.Flower


