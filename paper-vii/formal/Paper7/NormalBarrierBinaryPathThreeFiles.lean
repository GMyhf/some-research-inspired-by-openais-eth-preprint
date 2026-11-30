import Paper7.NormalBarrierBinaryPathExecution
/-! A single computation of the defining polynomial prepares the three
ordinary root files. The three independent fair tapes are complete
coordinate words and have no rejection step. -/
noncomputable section
namespace Paper7.NormalBarrier.BinaryPath.Historical
open NativeDfsControl NativeDfsControl.Files NativeDfsActive NativeValueOracle Geometry
open LiteralBasis QuadraticVerifier BinaryModulus WordClass.Physical CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
attribute [local irreducible] Prints Computes

namespace FairTape
def row (a:Public):Fin (a.w+1)→Fin (n a.w+1)→Bool:=
  Fin.lastCases (fun j=>a.coins.2 (Fin.cast (LiteralBasis.width a.w) j)) a.coins.1
def digits (a:Public) (k:Fin ((a.w+1)*(n a.w+1))):=Function.uncurry (row a) (finProdFinEquiv.symm k)
def data_ (a:Public):=List.ofFn (digits a)
def input (a:Public):=pair (tally a.w) (data_ a)
theorem length_ (a:Public):(data_ a).length=(a.w+1)*StatePath.degree a.w:=by
  simp only [data_,List.length_ofFn,LiteralBasis.width]
theorem cast_list {m d:ℕ} (h:m=d) (f:Fin d→Bool):
    List.ofFn (fun i=>f (Fin.cast h i))=List.ofFn f:=by subst d;rfl
theorem cell (p:Public) (i:Fin (p.w+1)) (j:Fin (n p.w+1)):
    (data_ p)[(finProdFinEquiv (i,j)).val]?.getD false=row p i j:=by
  rw [data_,List.getElem?_ofFn,dif_pos (finProdFinEquiv (i,j)).isLt]
  exact congrArg (Function.uncurry (row p)) (finProdFinEquiv.symm_apply_apply (i,j))
def stream (w:ℕ) (c:Coins w):Fin ((w+1)*(n w+1))→Bool:=digits ⟨w,c⟩
theorem injective (w:ℕ):Function.Injective (stream w):=by
  intro c d h
  have eq_ (i:Fin (w+1)) (j:Fin (n w+1)):row ⟨w,c⟩ i j=row ⟨w,d⟩ i j:=by
    have e:=congrFun h (finProdFinEquiv (i,j))
    simpa only [stream,digits,Equiv.symm_apply_apply,Function.uncurry] using e
  apply Prod.ext
  · funext i j
    simpa only [row,Fin.lastCases_castSucc] using eq_ i.castSucc j
  · funext j
    have e:=eq_ (Fin.last w) (Fin.cast (LiteralBasis.width w).symm j)
    simpa only [row,Fin.lastCases_last,Fin.cast_cast,Fin.cast_refl] using e
def equivalence (w:ℕ):Coins w≃(Fin ((w+1)*(n w+1))→Bool):=
  Equiv.ofBijective (stream w) ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨injective w,by rw [coin_count];simp only [Fintype.card_fun,Fintype.card_bool,Fintype.card_fin,LiteralBasis.width]⟩)
theorem dimension:Num input (fun a=>n a.w+1):=by
  exact ((copy input).first.then_ (degreeBytes.reindex Public.w)).congr (fun a=>congrArg tally (LiteralBasis.width a.w).symm)
theorem extract {A:Type} {src:A→Word} (p:A→Public) (i:(a:A)→Fin ((p a).w+1))
    (key:Prints src (input∘p)) (which:Num src (fun a=>(i a).val)):
    Prints src (fun a=>List.ofFn (row (p a) (i a))):=by
  let d:=fun a:A=>n (p a).w+1
  let terms:=indexed src d
  have width_:Num src d:=key.then_ (dimension.reindex p)
  have cells:=((copy terms).first.then_ (key.reindex Sigma.fst)).second
  have stride:Num terms (fun t=>d t.1):=(copy terms).first.then_ (width_.reindex Sigma.fst)
  have x:Num terms (fun t=>(i t.1).val):=(copy terms).first.then_ (which.reindex Sigma.fst)
  apply vector src d (fun a=>row (p a) (i a)) width_
  apply (Rows.readDefault cells ((copy terms).second.tallyAdd (ChoiceGrid.multiply stride x))).congr
  exact fun t=>congrArg List.singleton (cell (p t.1) (i t.1) t.2)
theorem ordinary:Prints input Public.raw:=by
  let rows:=indexed input Public.w
  have inner:=extract (src:=rows) (fun q:At Public.w=>q.1) (fun q=>q.2.castSucc) (copy rows).first (copy rows).second
  have first:Prints rows (fun q=>List.ofFn (q.1.coins.1 q.2)):=inner.congr (by intro q;simp [row])
  have table_:=OwnedTemplateFiles.collect input Public.w (fun a i=>List.ofFn (a.coins.1 i)) (copy input).first first
  have last:=extract id (fun a=>Fin.last a.w) (copy input) (copy input).first
  have functional:Prints input (fun a=>List.ofFn a.coins.2):=last.congr (by
    intro a;change List.ofFn (row a (Fin.last a.w))=_
    rw [row,Fin.lastCases_last];exact cast_list ..)
  exact (copy input).first.both (table_.both functional)
end FairTape
structure Three where
  base:Experiment
  coins:Fin 3→Coins base.a.width
def Three.at_ (a:Three) (j:Fin 3):=withTape a.base (a.coins j)
def Three.tapes (a:Three):=OwnedTemplateFiles.table (fun j=>(a.at_ j).kit.raw)
def Three.raw (a:Three):=pair a.base.job.input a.tapes
def Three.stored (a:Three):=pair (RawTape.bits (FieldModulus.coefficients (n a.base.a.width))) a.raw
theorem cache_three:Prints Three.raw Three.stored:=by
  have w:Num Three.raw (fun a=>a.base.a.width):=(copy Three.raw).first.then_ (marks.reindex (fun a:Three=>a.base.job))
  exact (w.then_ (modulusBytes.reindex (fun a:Three=>a.base.a.width))).both (copy Three.raw)
abbrev Cell:=At (fun _:Three=>3)
def rowKey:=indexed Three.stored (fun _:Three=>3)
def Cell.x (a:Cell):=a.1.at_ a.2
theorem original_row:Prints rowKey (fun a=>(a.1.at_ a.2).graph.source):=by
  let r:=copy rowKey
  have old:Prints rowKey (fun a=>(Cell.x a).job.input):=r.first.second.first
  have coins:=OwnedTemplateFiles.select (fun a:Cell=>fun j=>(a.1.at_ j).kit.raw) r.first.second.second Sigma.snd r.second
  have desc:Prints rowKey (fun a=>(Cell.x a).directory):=old.both (r.first.first.both coins)
  exact Geometry.originalFile (fun a:Cell=>(Cell.x a).job) (fun a=>(Cell.x a).directory) old desc
theorem three_files:Prints Three.raw (fun a=>OwnedTemplateFiles.table (fun j=>(a.at_ j).graph.source)):=
  cache_three.then_ (OwnedTemplateFiles.collect Three.stored (fun _=>3) _ (constant _ (tally 3)) original_row)
def Three.draws (a:Three):=pair a.base.job.input (OwnedTemplateFiles.table (fun j=>FairTape.input (a.at_ j).kit))
theorem from_fair_tapes:Prints Three.draws (fun a=>OwnedTemplateFiles.table (fun j=>(a.at_ j).graph.source)):=by
  let entries:=indexed Three.draws (fun _=>3)
  have stream:=OwnedTemplateFiles.select (fun (z:Cell) j=>FairTape.input (z.1.at_ j).kit)
    (src:=entries) (copy entries).first.second Sigma.snd (copy entries).second
  have gather:=OwnedTemplateFiles.collect Three.draws (fun _=>3) (fun (a:Three) j=>(a.at_ j).kit.raw)
    (constant _ (tally 3)) (stream.then_ (FairTape.ordinary.reindex (fun z:Cell=>(z.1.at_ z.2).kit)))
  exact ((copy Three.draws).first.both gather).then_ three_files
theorem total_fair_bits (w:ℕ):Fintype.card (Fin 3→Coins w)=2^(3*((w+1)*StatePath.degree w)):=by
  rw [Fintype.card_fun,Fintype.card_fin,coin_count,←pow_mul,Nat.mul_comm]
def Three.returned (a:Three):=OwnedTemplateFiles.table (fun j=>(sourceProblem (a.at_ j)).answer)
def Three.bit (a:Three) (j:Fin 3):=RankReduction.Tape.bit (realTrial a.base.q (a.coins j))
def anyHit (f:Fin 3→Bool):=(f 0 || f 1) || f 2
theorem read_answer (j:Fin 3):Prints Three.returned (fun a=>[a.bit j]):=by
  have row:=OwnedTemplateFiles.select (fun (a:Three) j=>(sourceProblem (a.at_ j)).answer)
    (src:=Three.returned) (copy Three.returned) (fun _=>j) (constant Three.returned (tally j.val))
  exact row.congr (fun a=>answer (a.at_ j))
theorem flag_or {A:Type} {src:A→Word} {f g:A→Bool} (l:Prints src (fun a=>[f a]))
    (r:Prints src (fun a=>[g a])):Prints src (fun a=>[f a || g a]):=by
  apply (NativeDfsLeaf.MaskFile.choose l (constant src [true]) r).congr
  intro a;cases f a <;>rfl
theorem verdict:Prints Three.returned (fun a=>[anyHit a.bit]):=flag_or (flag_or (read_answer 0) (read_answer 1)) (read_answer 2)
theorem any_false (f:Fin 3→Bool):anyHit f=false ↔ ∀j,f j=false:=by
  rw [anyHit,Bool.or_eq_false_iff,Bool.or_eq_false_iff]
  constructor
  · rintro ⟨⟨a,b⟩,c⟩ j
    fin_cases j <;>assumption
  · intro h;exact ⟨⟨h 0,h 1⟩,h 2⟩
def allMiss (x:Experiment):=Finset.univ.filter (fun c:Fin 3→Coins x.a.width=>anyHit (Three.bit ⟨x,c⟩)=false)
theorem miss_set (x:Experiment):allMiss x=Fintype.piFinset (fun _:Fin 3=>miss x):=by
  ext c
  simp only [allMiss,Finset.mem_filter,Finset.mem_univ,true_and,any_false,Fintype.mem_piFinset,miss,answer,List.cons.injEq,and_true]
  rfl
theorem three_trial_bound (x:Experiment) (W:Finset (Finset (Fin x.a.width))) (yes:W.Nonempty)
    (odd:∀A∈W,Odd (OwnedLocals.extensions x.a.model A).card)
    (reject:∀A∉W,(OwnedLocals.extensions x.a.model A).card=0):
    64*(allMiss x).card≤27*Fintype.card (Fin 3→Coins x.a.width) ∧
    2*(allMiss x).card<Fintype.card (Fin 3→Coins x.a.width):=by
  rw [miss_set];exact (rates_ x W yes odd reject).2
end Paper7.NormalBarrier.BinaryPath.Historical
#print axioms Paper7.NormalBarrier.BinaryPath.Historical.three_files
#print axioms Paper7.NormalBarrier.BinaryPath.Historical.from_fair_tapes
#print axioms Paper7.NormalBarrier.BinaryPath.Historical.verdict
#print axioms Paper7.NormalBarrier.BinaryPath.Historical.three_trial_bound
