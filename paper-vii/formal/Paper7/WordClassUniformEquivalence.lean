import Paper7.WordClassUniformModel
import Paper7.WordClassTableauSource

noncomputable section
namespace Paper7.WordClass.Uniform
open NativeDfsControl NativeDfsControl.Files NativeValueOracle
open CircuitLanguages CircuitLanguages.Preparation CircuitLanguages.Relativized ReductionLanguages
open Physical WordSimulation WordSimulation.MultiTape
attribute [local irreducible] Prints Computes
set_option maxHeartbeats 950000

theorem printed_small {f:ℕ→W} (given:Prints tally f):PolyBound (fun n=>(f n).length):=by
  obtain ⟨C,e,bound⟩:=given.size_bound
  exact ⟨C,e,fun n=>by simpa only [tally,List.length_replicate] using bound n⟩

theorem width_small {q:ℕ→ℕ} (given:Num tally q):PolyBound q:=by
  simpa only [tally,List.length_replicate] using printed_small given

theorem clock_output (D:Decider) (o:Fin D.k) (g:Input→Input) (p:ℕ→ℕ) (clock:PrintsWithin D o g p)
    (x:Input) (t:ℕ) (enough:p x.1≤t) {q:ℕ} (bits:Fin q→Bool) (same:g x=⟨q,bits⟩) (j:Fin q):
    (MultiTape.run D.machine (D.initial x) t).tape o j.val 0=bits j := by
  obtain ⟨u,within,stopped,_,cells⟩:=clock x
  have hu:u≤t:=within.trans enough
  have pad:MultiTape.run D.machine (D.initial x) t=MultiTape.run D.machine (D.initial x) u:=by
    rw [←Nat.add_sub_of_le hu,run_add,stopped_padding D _ stopped]
  rw [pad,cells,same]
  simp [RawWriter.sourceCell,j.isLt]

theorem reverse {q:ℕ→ℕ} {on:Promise} {f:FunctionFamily q} (sized:Num tally q) (p:ordinary q on f):
    words q on f := by
  unfold ordinary Prints at p
  obtain ⟨D,o,g,A,e,clock,correct⟩:=p
  let t:=fun n=>A*(n+1)^e+q n
  have clockFile:Num tally t:=Capped.totalize (MainUniform.Numbers.plus
    (MainUniform.Numbers.mul (constant tally (tally A)).computes
      (MainUniform.Numbers.timesPower e (copy tally).successor.computes)) sized.computes)
  have fit (n:ℕ):q n≤n+t n+1:=by dsimp [t];omega
  let a:=fun n=>Tableau.source D o n (t n) (q n) (fit n)
  let c:=fun n=>(Syntax.mutable (a n))
  have generated:Prints tally (fun n=>Mutable.file (a n)):=Tableau.generated D o id t q (copy tally) clockFile sized fit
  have ct:Prints tally (fun n=>(c n).file):=generated.tag true
  have shape (n:ℕ):(c n).native.outputs.length=q n:=by simp [c,a,Tableau.source,Tableau.ports,Syntax.native,Mutable.program,adapter]
  have batch:PolyBound (fun n=>((a n).body).length):=by
    apply (printed_small generated).dominated
    intro n
    have h:=NormalBarrier.QuotientRecovery.FoldFiles.length_ ((a n).body.map Mutable.instruction)
    simp only [List.length_map] at h
    simp only [Mutable.file,NativeDfsLeaf.Product.pair_size]
    omega
  have qs:=width_small sized
  have code_:PolyBound (fun n=>bytes (c n).native):=by
    let major:=(((PolyBound.identity.add qs).add batch).add (PolyBound.constant 5))
    apply ((PolyBound.constant 500).mul (major.pow 2)).dominated
    intro n
    have price:=raw_adapter_size (a n).n (a n).ports.length (a n).body (fun i=>(a n).ports[i])
    change bytes (Mutable.program (a n))≤500*(n+(a n).ports.length+(a n).body.length+5)^2 at price
    have pn:(a n).ports.length=q n:=List.length_ofFn
    rw [pn] at price
    exact price
  refine ⟨c,shape,ct,((PolyBound.identity.add qs).add code_).add (PolyBound.constant 1),?_⟩
  intro n x hx j
  have actual:g ⟨n,x⟩=⟨q n,f n x⟩:=by
    have h:=correct ⟨⟨n,x⟩,hx⟩
    change g (Fields.word (Fields.bits ⟨n,x⟩))=Fields.word (Fields.bits ⟨q n,f n x⟩) at h
    simpa only [Fields.word_bits] using h
  have out:=Tableau.return_eq D o x (t n) (q n) (fit n)
  have native_:=Mutable.native (a n) x
  have seen:List.ofFn (result (c n).native x (c n).clock)=
      List.ofFn (fun i:Fin (q n)=>(MultiTape.run D.machine (D.initial ⟨n,x⟩) (t n)).tape o i.val 0):=native_.trans out
  have idx:=congrArg (fun bits:W=>bits[j.val]?.getD false) seen
  have fit0:j.val<(c n).native.outputs.length:=by rw [shape];exact j.isLt
  have position0:j.val<(List.ofFn (result (c n).native x (c n).clock)).length:=by simpa only [List.length_ofFn] using fit0
  have position1:j.val<(List.ofFn (fun i:Fin (q n)=>(MultiTape.run D.machine (D.initial ⟨n,x⟩) (t n)).tape o i.val 0)).length:=by simp
  simp only [List.getElem?_eq_getElem position0,List.getElem?_eq_getElem position1,Option.getD_some,List.getElem_ofFn] at idx
  exact idx.trans (clock_output D o g _ clock ⟨n,x⟩ (t n) (Nat.le_add_right ..) _ actual j)

/-- At a uniformly specified input and output interface, native word
programs with actual uniform constructors give precisely ordinary
polynomial-time functions on the promise. -/
theorem equivalence (q:ℕ→ℕ) (on:Promise) (f:FunctionFamily q) (sized:Num tally q):
    words q on f ↔ ordinary q on f := ⟨forward,reverse sized⟩

end Paper7.WordClass.Uniform
#print axioms Paper7.WordClass.Uniform.equivalence
