import Paper7.NativeValueChoiceGrid

/-! The two published mode bounds and every row's canonical spelling
are checked in ordinary polynomial time on the actual flat guess. -/
noncomputable section
namespace Paper7.NativeValueOracle.ChoiceGrid
open NativeDfsControl NativeDfsControl.Files NativeDfsLeaf CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open scoped BigOperators
attribute [local irreducible] Prints Computes
variable {α:Type} (G:Grid α)

theorem collect (s:α→Files.Word) (n:α→ℕ) (f:(a:α)→Fin (n a)→Files.Word)
    (size_:Prints s (fun a=>tally (n a)))
    (each_:Prints (fun z:Σa,Fin (n a)=>pair (s z.1) (tally z.2.val)) (fun z=>f z.1 z.2)):
    Prints s (fun a=>(List.finRange (n a)).flatMap (f a)):=by
  let one:=fun (a:α) (j:ℕ)=>if h:j<n a then f a ⟨j,h⟩ else []
  have entry:Computes (fun z:Σa,Fin (n a)=>pair (s z.1) (tally z.2.val)) (fun z=>one z.1 z.2.val):=
    each_.computes.congr (fun z=>by simp only [one,dif_pos z.2.isLt])
  apply (Capped.totalize (collected s n one size_ entry)).congr;intro a
  rw [NativeDfsBatch.collected,←List.map_coe_finRange,List.flatMap_map];apply List.flatMap_congr
  intro j _;exact dif_pos j.isLt

theorem sum_file {s:α→Files.Word} {n:α→ℕ} (f:(a:α)→Fin (n a)→ℕ)
    (size_:Prints s (fun a=>tally (n a)))
    (each_:Prints (fun z:Σa,Fin (n a)=>pair (s z.1) (tally z.2.val)) (fun z=>tally (f z.1 z.2))):
    Prints s (fun a=>tally (∑j,f a j)):=by
  apply (collect s n (fun a j=>tally (f a j)) size_ each_).length_.congr;intro a;apply congrArg tally
  simp only [List.length_flatMap,←List.ofFn_eq_map,List.sum_ofFn,tally,List.length_replicate]

structure Limits where
  weights:(a:α)→Fin (G.rows a)→ℕ
  degree:α→ℕ
  rows:Prints G.source (fun a=>tally (G.rows a))
  cols:Prints G.source (fun a=>tally (G.cols a))
  measured:Prints G.source (fun a=>tally (degree a))
  weight:Prints (fun z:Σa,Fin (G.rows a)=>pair (G.source z.1) (tally z.2.val)) (fun z=>tally (weights z.1 z.2))

abbrev All (v:Guess G):Prop:=∀j,canonical G ⟨v,j⟩=true
def degree_ (v:Guess G):ℕ:=∑j,value G ⟨v,j⟩
def fee (L:Limits G) (v:Guess G):ℕ:=∑j,L.weights v.1 j*value G ⟨v,j⟩
def valid (L:Limits G) (v:Guess G):Bool:=decide (All G v ∧ degree_ G v≤L.degree v.1 ∧ fee G L v≤G.cols v.1)

theorem and_ {s:α→Files.Word} {a b:α→Bool} (left:Prints s (fun x=>[a x])) (right:Prints s (fun x=>[b x])):
    Prints s (fun x=>[a x && b x]):=by
  apply (MaskFile.choose left right (constant s [false])).congr;intro x;cases a x <;>rfl

theorem compare {s:α→Files.Word} {m n:α→ℕ} (left:Prints s (fun x=>tally (m x))) (right:Prints s (fun x=>tally (n x))):
    Prints s (fun x=>[decide (m x≤n x)]):=by
  apply ((left.both right.successor).then_ (lessThan _ _)).congr;intro x
  simp only [tally,List.length_replicate,Nat.lt_succ_iff]

theorem valid_file (L:Limits G):Prints (source G) (fun v=>[valid G L v]):=by
  let s:=source G;let p:=copy s;let g:=fun v:Guess G=>G.rows v.1
  have r:=p.first.then_ (L.rows.reindex Sigma.fst)
  have val_:=number G L.cols
  have w:Prints (At.file G) (fun u=>tally (L.weights u.1.1 u.2)):=by
    let t:=copy (At.file G)
    exact (t.first.first.both t.second).then_ (L.weight.reindex (fun u:At G=>⟨u.1.1,u.2⟩))
  have deg:Prints s (fun v=>tally (degree_ G v)):=sum_file (fun v j=>value G ⟨v,j⟩) r val_
  have total:Prints s (fun v=>tally (fee G L v)):=sum_file (fun v j=>L.weights v.1 j*value G ⟨v,j⟩) r (multiply w val_)
  have allbits:=collect s g (fun v j=>[canonical G ⟨v,j⟩]) r (canonical_file G L.cols)
  let fails:=fun v:Guess G=>((List.finRange (g v)).flatMap (fun j=>[canonical G ⟨v,j⟩])).flatMap (fun b=>if b then [] else [false])
  have failures:Prints s fails:=allbits.then_ (substitute _ (fun b=>if b then [] else [false]))
  have empty (v:Guess G):(fails v).length=0 ↔ All G v:=by
    simp only [fails,List.length_eq_zero_iff,List.flatMap_eq_nil_iff,List.mem_flatMap,List.mem_finRange,true_and,List.mem_singleton]
    constructor
    · intro h j;have z:=h _ ⟨j,rfl⟩;cases e:canonical G ⟨v,j⟩ <;>simp [e] at z ⊢
    · rintro h _ ⟨j,rfl⟩;rw [h j];rfl
  have clean:Prints s (fun v=>[decide (All G v)]):=by
    apply (failures.ifEmpty (constant s [true]) (constant s [false])).congr;intro v
    by_cases yes:All G v
    · rw [if_pos ((empty v).mpr yes),decide_eq_true yes]
    · rw [if_neg (fun h=>yes ((empty v).mp h)),decide_eq_false yes]
  have one:=compare deg (p.first.then_ (L.measured.reindex Sigma.fst))
  have two:=compare total (p.first.then_ (L.cols.reindex Sigma.fst))
  apply (and_ clean (and_ one two)).congr;intro v;unfold valid;simp only [Bool.decide_and]

end Paper7.NativeValueOracle.ChoiceGrid
#print axioms Paper7.NativeValueOracle.ChoiceGrid.valid_file
