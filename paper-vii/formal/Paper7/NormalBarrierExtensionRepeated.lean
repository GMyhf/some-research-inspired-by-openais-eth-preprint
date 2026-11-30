import Paper7.NormalBarrierExtensionCoinRun
/-! Three genuine calls share one prepared field file. The random data consist
of blocks of fair bits. Each block has every bit string as one possible seed. -/
noncomputable section
namespace Paper7.NormalBarrier.ExtensionNetwork
open NativeDfsControl NativeDfsControl.Files NativeDfsExtension NativeDfsActive NativeValueOracle
open MainUniform MainUniform.SumDispatch CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open OwnedTemplateFiles WordClass.Physical
open scoped Classical
attribute [local irreducible] Prints

abbrev Source.Array (a:Source):=Sampling.Seed (K:=a.K) a.width (Sampling.drawBudget a.width)
abbrev Source.blockSize (a:Source):=a.width*Sampling.drawBudget a.width*(FieldModulus.encoding a.n).e
abbrev Source.Raw (a:Source):=Fin a.blockSize→Bool

def Source.fair (a:Source):a.Array ≃ a.Raw:=(FieldModulus.encoding a.n).rawEquiv _ _

structure Three (C:ℕ) where
  host:Source
  bits:Fin 3→host.Raw
  hidden:ℕ
  feasible:∀i,host.hidden i≤hidden
  geom:History.RootBounds host.base C
def Three.experiment (q:Three C) (j:Fin 3):Experiment C:=
  ⟨⟨q.host,q.host.fair.symm (q.bits j)⟩,q.hidden,q.feasible,q.geom⟩
def Three.rows (q:Three C) (i:Fin 3):=List.ofFn (q.bits i)
def Three.warm (q:Three C):=pair q.host.cache (table q.rows)
def Three.cold (q:Three C):=pair q.host.raw (table q.rows)
def Three.verdict (q:Three C):Bool:=decide (∃j,(q.experiment j).coin.verdict=true)
def Three.out (q:Three C):Files.Word:=[q.verdict]
abbrev Three.gas (K:ℕ) (q:Three C):=(2^q.hidden+1)*D1Budget.rounded K q.host.graph.s q.host.graph.delta
abbrev Indexed (C:ℕ):=Σ_:Three C,Fin 3
abbrev Indexed.source (C:ℕ):Indexed C→Word:=key Three.warm (n:=fun _=>3)
theorem Three.raw_exact (q:Three C) (j:Fin 3):(q.experiment j).coin.raw.raw=q.rows j:=by
  change List.ofFn (q.host.fair (q.host.fair.symm (q.bits j)))=_
  rw [Equiv.apply_symm_apply];rfl

theorem Indexed.coin_file (C:ℕ):Prints (Indexed.source C) (fun i=>(i.1.experiment i.2).file):=by
  let s:=Indexed.source C
  have block:Prints s (fun i=>i.1.rows i.2):=
    OwnedTemplateFiles.select (fun i:Indexed C=>i.1.rows) (copy s).first.second Sigma.snd (copy s).second
  apply (copy s).first.first.both (block.congr (fun i=>(i.1.raw_exact i.2).symm))

theorem Three.prepare (C:ℕ):Prints (Three.cold (C:=C)) Three.warm:=
  ((copy Three.cold).first.then_ (Source.cache_file.reindex Three.host)).both (copy Three.cold).second

theorem Three.actual (C:ℕ):∃K:ℕ,DensePacketRing.Timed (Three.cold (C:=C)) Three.out (Three.gas K) ∧
    DensePacketRing.Timed (Three.warm (C:=C)) Three.out (Three.gas K):=by
  obtain ⟨K,run_⟩:=Experiment.machine C
  let gas:=Three.gas (C:=C) K
  let s:=Three.warm (C:=C)
  have pos (q:Three C):0<gas q:=Nat.mul_pos (Nat.succ_pos _) (D1Budget.positive ..)
  have item:DensePacketRing.Timed (Indexed.source C) (fun i=>(i.1.experiment i.2).out) (gas∘Sigma.fst):=
    DensePacketRing.Timed.pre (Indexed.coin_file C) (run_.reindex (fun i:Indexed C=>i.1.experiment i.2)) (fun i=>pos i.1)
  let bits:=fun q:Three C=> (List.ofFn (fun j=>(q.experiment j).out)).flatten
  have all_:DensePacketRing.Timed s bits gas:=DensePacketRing.Timed.many (fun _=>3)
    (fun q j=>(q.experiment j).out) (Numbers.const s 3) (fun _=>show 0<3 by decide) pos item
  let after_:=fun q:Three C=>pair (bits q) (s q)
  have test:=flag_has_true (copy after_).first
  have finish:Prints after_ Three.out:=by
    apply test.congr;intro q
    change [decide (true∈(List.ofFn (fun j=>[(q.experiment j).coin.verdict])).flatten)]=[decide (∃j,(q.experiment j).coin.verdict=true)]
    let f:=fun j:Fin 3=>(q.experiment j).coin.verdict
    have eq_:true∈(List.ofFn (fun j=>[f j])).flatten ↔ ∃j,f j=true:=by
      constructor
      · intro h;obtain ⟨row,mem,hit⟩:=List.mem_flatten.mp h
        obtain ⟨j,rfl⟩:=List.mem_ofFn.mp mem
        exact ⟨j,(List.mem_singleton.mp hit).symm⟩
      · rintro ⟨j,hit⟩;exact List.mem_flatten.mpr ⟨[f j],List.mem_ofFn.mpr ⟨j,rfl⟩,List.mem_singleton.mpr hit.symm⟩
    by_cases h:∃j,f j=true
    · exact congrArg (fun b=>[b]) ((decide_eq_true (eq_.mpr h)).trans (decide_eq_true h).symm)
    · exact congrArg (fun b=>[b]) ((decide_eq_false (mt eq_.mp h)).trans (decide_eq_false h).symm)
  have warm_:=all_.after finish.computes pos
  exact ⟨K,DensePacketRing.Timed.pre (prepare C) warm_ pos,warm_⟩

theorem Three.entropy (q:Three C): (∑i:Fin 3,(q.rows i).length)=3*q.host.blockSize:=by simp [rows]

theorem Three.one_sided (q:Three C) (empty:∀A,(OwnedLocals.extensions q.host.model A).card=0):q.out=[false]:=by
  simp [out,verdict,experiment,q.host.one_sided empty]

def Source.rejects (a:Source) (bits:Fin 3→a.Raw):Prop:=
  ∀j,(Coin.mk a (a.fair.symm (bits j))).verdict=false

theorem Three.misses (q:Three C):q.out=[false] ↔ q.host.rejects q.bits:=by
  simp [out,verdict,Source.rejects,experiment]

theorem Source.majority (a:Source) (W:Finset (Finset (Fin a.width))) (yes:W.Nonempty)
    (odd:∀A∈W,Odd (OwnedLocals.extensions a.model A).card) (reject:∀A∉W,(OwnedLocals.extensions a.model A).card=0):
    2*(Finset.univ.filter a.rejects).card<Fintype.card (Fin 3→a.Raw):=by
  let eqv:(Fin 3→a.Array)≃(Fin 3→a.Raw):=Equiv.piCongrRight (fun _=>a.fair)
  let miss:=Finset.univ.filter (fun s:a.Array=>(Coin.mk a s).verdict=false)
  have sets:(Fintype.piFinset (fun _:Fin 3=>miss)).map eqv.toEmbedding=Finset.univ.filter a.rejects:=by
    ext x
    constructor
    · intro hx;obtain ⟨y,hy,rfl⟩:=Finset.mem_map.mp hx
      apply Finset.mem_filter.mpr;refine ⟨Finset.mem_univ _,?_⟩;intro j
      change (Coin.mk a (a.fair.symm (a.fair (y j)))).verdict=false
      rw [Equiv.symm_apply_apply];exact (Finset.mem_filter.mp ((Fintype.mem_piFinset.mp hy) j)).2
    · intro hx;refine Finset.mem_map.mpr ⟨eqv.symm x,?_,eqv.apply_symm_apply _⟩
      apply Fintype.mem_piFinset.mpr;intro j
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hx).2 j⟩
  rw [←sets,Finset.card_map,←Fintype.card_congr eqv]
  exact a.random_hits W yes odd reject
theorem Three.input_length (q:Three C): q.cold.length=2*q.host.raw.length+3*(2*q.host.blockSize+1)+1:=by
  rw [cold,NativeDfsLeaf.Product.pair_size]
  have framed (xs:List Word) (h:∀w∈xs,w.length=q.host.blockSize):
      (QuotientRecovery.FoldFiles.frames xs).length=xs.length*(2*q.host.blockSize+1):=by
    induction xs with
    | nil=>simp only [QuotientRecovery.FoldFiles.frames,List.length_nil,Nat.zero_mul]
    | cons a xs ih=>
      rw [QuotientRecovery.FoldFiles.frames,NativeDfsLeaf.Product.pair_size,h a List.mem_cons_self,ih (fun v m=>h v (List.mem_cons_of_mem _ m)),List.length_cons,Nat.add_mul]
      omega
  have same (v:Word) (hv:v∈List.ofFn q.rows):v.length=q.host.blockSize:=by
    rcases List.mem_ofFn.mp hv with ⟨j,rfl⟩;exact List.length_ofFn
  rw [table,framed _ same,List.length_ofFn]

theorem Three.polynomial_input (C:ℕ):∃A d:ℕ,∀q:Three C,q.cold.length≤A*(q.host.raw.length+1)^d:=by
  let size:=fun q:Three C=>q.host.raw.length
  let r:=fun q:Three C=>Sampling.drawBudget q.host.width
  let deg:=fun q:Three C=>FieldParameters.degree q.host.graph.s q.host.width
  have w:Storage.Small size (fun q=>q.host.width):=Storage.Small.measured (Storage.Small.same size) (Source.width_file.reindex Three.host)
  have e:Storage.Small size deg:=Storage.Small.measured (Storage.Small.same size) ((Source.parameters.then_ (FieldParameters.degree_file.reindex Source.params)).reindex Three.host)
  have measured:Num (fun q:Three C=>q.host.raw) r:=FieldParameters.logarithm (Capped.totalize (Numbers.plus (Numbers.mul (Numbers.const _ 8)
    (Source.width_file.reindex Three.host).computes) (Numbers.const _ 8)))
  have small:Storage.Small size r:=Storage.Small.measured (Storage.Small.same size) measured
  have block:Storage.Small size (fun q=>q.host.blockSize):=by
    apply (w.mul small |>.mul e).of_le;intro q
    change _*_*((q.host.n+1))≤_*_*(FieldParameters.degree _ _)
    rw [Nat.sub_add_cancel (FieldParameters.positive ..)]
  have bound:=(((Storage.Small.const size 2).mul (Storage.Small.same size)).add ((Storage.Small.const size 3).mul
    (((Storage.Small.const size 2).mul block).add (Storage.Small.const size 1)))).add (Storage.Small.const size 1)
  obtain ⟨A,d,h⟩:=bound;exact ⟨A,d,fun q=>q.input_length.le.trans (h q)⟩

end Paper7.NormalBarrier.ExtensionNetwork
#print axioms Paper7.NormalBarrier.ExtensionNetwork.Three.actual
#print axioms Paper7.NormalBarrier.ExtensionNetwork.Source.majority
