import Paper7.NativeValueWeightedPaths

/-! Reading the bits of the genuine outer count returns either one
coefficient or the entire jet. Eliminating both oracle levels uses the
actual ordinary replacement of every query in the witness machine. -/
noncomputable section
namespace Paper7.NativeValueOracle.WeightedPaths
open NativeDfsControl NativeDfsControl.Files NativeDfsActive NativeDfsActive.History NativeDfsLeaf NativeDfsLeaf.RingFiles
open NativeDfsLagrange.Original CircuitLanguages CircuitLanguages.Preparation Relativized ReductionLanguages PermissionModulusSchedule
open scoped BigOperators
attribute [local irreducible] Prints Computes OneRound
set_option maxHeartbeats 1000000
variable {α:Type} (D:Domain α)
def word (q:Cell D):Files.Word:=NativeBinary.encode (D.w q.a) (coord D q (answer D q.a))
def complete (a:α):Files.Word:=block (D.s a) (D.w a) (D.ell a) (answer D a)
abbrev Row:=Σa,Fin (D.ell a)
abbrev Col:=Σr:Row D,Fin (degree (D.s r.1))
def at_ (v:Col D):Cell D:=⟨v.1.1,v.1.2,v.2⟩

theorem read_word (M:Dimensions D) (F:Input→ℕ)
    (correct:∀q:Cell D,(F (Fields.word (Cell.source D q)):FinitePrecision.Word (D.w q.a))=coord D q (answer D q.a)):
    OneRound (CountBits.oracle F) (Cell.source D) (word D):=by
  let src:=Cell.source D
  have own:Prints src (fun q=>Fields.bits (Fields.word (src q))):=(copy src).congr (fun q=>(Fields.bits_word (src q)).symm)
  have width:= (copy src).first.then_ (M.precision.reindex Cell.a)
  exact (count_word src (fun q=>Fields.word (src q)) (fun q=>D.w q.a) F own width).congr (fun q=>congrArg (NativeBinary.encode _) (correct q))

theorem all_words (M:Dimensions D) {F:Input→ℕ} (cell:OneRound (CountBits.oracle F) (Cell.source D) (word D)):
    OneRound (CountBits.oracle F) D.source (complete D):=by
  let l:=D.ell;let e:=fun r:Row D=>degree (D.s r.1)
  let rs:=fun r:Row D=>pair (D.source r.1) (tally r.2.val)
  let cs:=fun c:Col D=>pair (rs c.1) (tally c.2.val)
  have d:Prints rs (fun r=>tally (e r)):=(copy rs).first.then_ (M.extension.reindex Sigma.fst)
  have index_:Prints cs (fun c=>Cell.source D (at_ D c)):=(copy cs).first.first.both ((copy cs).first.second.both (copy cs).second)
  let one:=fun (r:Row D) (i:Fin (e r))=>word D (at_ D ⟨r,i⟩)
  have next:OneRound (CountBits.oracle F) cs (fun v=>one v.1 v.2):=OneRound.before index_.computes (cell.reindex (at_ D))
  have list:=OneRound.many rs e one d next
  apply (OneRound.many D.source l (fun a j=>(List.finRange (e ⟨a,j⟩)).flatMap (one ⟨a,j⟩)) M.jets list).congr
  intro a;let deg:=degree (D.s a)
  let arr:=PermissionJetRingRegisters.array _ (PermissionModulusLift.monic (D.s a)) (real_degree _) (answer D a)
  change _=PermissionCoordinateInput.xBlock (D.w a) (D.ell a) deg arr
  rw [RootWord.flatten _ _ _ _ (by rw [show deg=degree (D.s a) from rfl,dim];omega)]
  change (List.finRange (D.ell a)).flatMap _=(List.range (D.ell a)).flatMap _
  rw [←List.map_coe_finRange,List.flatMap_map];apply List.flatMap_congr;intro r _
  change (List.finRange deg).flatMap _=(List.range deg).flatMap _
  rw [←List.map_coe_finRange,List.flatMap_map];rfl

theorem original_file (M:Dimensions D) (O:Input→ℕ) (std:CountCompiler.IsCount O) (run_:Stage O (file D) (output D)):
    ∃F:Input→ℕ,Complexity.SharpP (CountBits.oracle O) F ∧
      OneRound (CountBits.oracle F) (Cell.source D) (word D) ∧ OneRound (CountBits.oracle F) D.source (complete D):=by
  obtain ⟨F,member,correct⟩:=original D M O std run_
  have cell:=read_word D M F correct
  exact ⟨F,member,cell,all_words D M cell⟩

theorem ordinary_file (M:Dimensions D) (hyp:CountsInFP) (O:Input→ℕ) (std:CountCompiler.IsCount O) (fp:CountFP O)
    (run_:Stage O (file D) (output D)):Prints D.source (complete D):=by
  obtain ⟨response,calls,suffix⟩:=staged D M O std run_
  have n:Prints (Cell.source D) (fun q=>tally (q.N D)):=(copy _).first.then_ ((M.choices.tallyAdd M.precision).reindex Cell.a)
  obtain ⟨F,member,counts⟩:=Padding.without_oracle (RawCount.bits fp) (Cell.source D) (Cell.N D) n response _ calls suffix
  have cell:=read_word D M F (fun q=>by rw [counts,count D q])
  exact (all_words D M cell).simulated (RawCount.bits (hyp F member))

end Paper7.NativeValueOracle.WeightedPaths
#print axioms Paper7.NativeValueOracle.WeightedPaths.original_file
#print axioms Paper7.NativeValueOracle.WeightedPaths.ordinary_file
