import Paper7.NormalBarrierSparseWalshCITapeOriginalRate
import Paper7.NormalBarrierSparseWalshCIExact
import Paper7.NormalBarrierQuotientRecoveredOutput

/-! A decoder view of the entire standard output file. It strips the
stored length-free bit escaping, selects the row by its physical
seed/mask label, reads its signed field and proves that the resulting
observations recover the original spectrum and count. -/
noncomputable section
namespace Paper7.NormalBarrier.SparseWalshCI.TapeSeed
open QuadraticVerifier QuotientRecovery WalshTape TraceSlices Condenser NativeDfsControl.Files
open CircuitLanguages CircuitLanguages.Preparation

def unlist : Word→Word→List Word
  | [],_=>[]
  | [true],_=>[]
  | true::b::tail,acc=>unlist tail (b::acc)
  | false::tail,acc=>acc.reverse::unlist tail []
theorem unlist_one (a r tail:Word):
    unlist (Scratch.Map.pairs a++false::tail) r=(r.reverse++a)::unlist tail [] := by
  induction a generalizing r with
  | nil=>simp [unlist,Scratch.Map.pairs]
  | cons b a ih=>
    change unlist (Scratch.Map.pairs a++false::tail) (b::r)=(r.reverse++b::a)::unlist tail []
    rw [ih];simp [List.append_assoc]
theorem unlist_exact (rows:List Word):unlist (Scratch.Map.records rows) []=rows := by
  induction rows with
  | nil=>rfl
  | cons a l ih=>
    change unlist ((Scratch.Map.pairs a++[false])++Scratch.Map.records l) []=_
    rw [List.append_assoc]
    change unlist (Scratch.Map.pairs a++false::Scratch.Map.records l) []=_
    rw [unlist_one,ih];rfl

def rowFor {ι:Type} [DecidableEq ι] (key:ι):List ι→List Word→Word
  | a::as,b::bs=>if a=key then b else rowFor key as bs
  | _,_=>[]
theorem row_lookup {ι:Type} [DecidableEq ι] (f:ι→Word) (keys:List ι) (k:ι) (mem:k∈keys):
    rowFor k keys (keys.map f)=f k := by
  induction keys with
  | nil=>simp at mem
  | cons a as ih=>by_cases hit:a=k
                  · simp [rowFor,hit]
                  · exact (show rowFor k (a::as) ((a::as).map f)=rowFor k as (as.map f) by simp [rowFor,hit]).trans (ih ((List.mem_cons.mp mem).resolve_left (Ne.symm hit)))
theorem mem_flag (f:Option (Fin v)):f∈TapeMeasure.flags v:=by cases f with
  | none=>exact List.mem_cons_self
  | some j=>exact List.mem_cons_of_mem _ (List.mem_ofFn.mpr ⟨j,rfl⟩)
theorem all_channels (t:Fin q) (f:Option (Fin v)):(t,f)∈TapeMeasure.channels q v:=
  List.mem_flatMap.mpr ⟨t,Storage.seed_full t,List.mem_map.mpr ⟨f,mem_flag f,rfl⟩⟩

def measuredRow (p:Origin) (t:ℕ) (data:Word) (j:Fin (2^(p.degree t))) (f:Option (Fin p.v)):=
  rowFor (j,f) (TapeMeasure.channels _ p.v) (unlist data [])
theorem measured_exact (p:Origin) (t:ℕ) (j:Fin (2^(p.degree t))) (f:Option (Fin p.v)):
    measuredRow p t (p.spectra t) j f=TapeRead.sample (extended (predicate p.c)) (p.lib t)[j.val] f := by
  rw [measuredRow,Origin.spectra,unlist_exact]
  let fn:=fun (k:Fin (2^(p.degree t))×Option (Fin p.v))=>TapeRead.sample (extended (predicate p.c)) (p.lib t)[k.1.val] k.2
  change rowFor (j,f) (TapeMeasure.channels _ p.v) ((TapeMeasure.channels _ p.v).map fn)=fn (j,f)
  exact row_lookup fn _ _ (all_channels j f)

def fromFile (p:Origin) (t:ℕ) (data:Word):Decoding.Data (Fin (2^(p.degree t))) (X (p.B t)) p.v:=
  fun j f a=>
    let i:=((numbered (p.B t)).symm a).val
    let raw:=fun flag=>TapeRead.read_ (p.B t+1) (measuredRow p t data j flag) i
    match f with
    | none=>(2:ℤ)^p.v*raw none/(2:ℤ)^(p.B t)
    | some i=>(2:ℤ)^p.v*(raw none-raw (some i))/(2*(2:ℤ)^(p.B t))

theorem fromFile_exact (p:Origin) (t:ℕ):
    fromFile p t (p.spectra t)=Decoding.observed (fun j x=>maps (p.lib t) j x) (target p.c) := by
  funext j f a
  let i:Fin (2^(p.B t)):=(numbered (p.B t)).symm a
  have bin:Coordinates.big (p.B t) i.val=a:=(Recovered.numbered_big _ i).symm.trans ((numbered _).apply_symm_apply a)
  have eq_:=TapeRead.observation_exact (extended (predicate p.c)) (p.lib t)[j.val] f i.val i.isLt
  change TapeRead.observation _ _ f i.val=Decoding.observed (fun j x=>maps (p.lib t) j x) (target p.c) j (id f) (Coordinates.big (p.B t) i.val) at eq_
  rw [bin] at eq_;apply Eq.trans _ eq_
  cases f <;> simp only [fromFile,measured_exact,TapeRead.observation,i] <;> rfl

def recovered (p:Origin) (t:ℕ) (data:Word):=
  Decoder.iterate (fromFile p t data) (fun j x=>maps (p.lib t) j x) p.k ⟨0,Nat.two_pow_pos _⟩ (p.v+p.v+1)

theorem recovered_file (p:Origin) (t:ℕ) (tp:0<t) (sp:0<p.s) (promise:(spectrum (predicate p.c)).card≤p.s):
    let model:=recovered p t (p.spectra t)
    Trie.read p.v model=target p.c ∧ (Trie.keys model).length≤p.s ∧
    Trie.read p.v model 0/(2:ℤ)^(p.v-p.n)=(accepted p.c.eval:ℤ) := by
  obtain ⟨loss_,ld,ex⟩:=expanded p t tp sp
  have ok:(support (extended (predicate p.c))).card≤p.k:=le_min ((prepared_card _).le.trans promise)
    ((Finset.card_le_univ _).trans_eq (card_cube p.v))
  have exact_:Trie.read p.v (recovered p t (p.spectra t))=target p.c:=by
    rw [recovered,fromFile_exact];exact Decoder.sparse _ _ p.k loss_ ld ex _ p.v (walsh_bound _) ok
  exact ⟨exact_,(Decoder.iterate_size ..).trans (min_le_left ..),by rw [exact_];exact zero_readout p.c⟩

end Paper7.NormalBarrier.SparseWalshCI.TapeSeed
#print axioms Paper7.NormalBarrier.SparseWalshCI.TapeSeed.recovered_file

