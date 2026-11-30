import Paper7.MainUniformRowArgumentFile
import Paper7.NativeValueTotalFile

/-! A physical finite-mask rank/select interface in increasing original index order.
Rows may be entirely empty. The select domain consists of the occupied ordinals. -/
noncomputable section
namespace Paper7.MainUniform.FilterRank
open NativeDfsControl NativeDfsControl.Files Numbers Labels
open scoped BigOperators

def active {n:ℕ} (m:Fin n→Bool):Finset (Fin n):=Finset.univ.filter (fun i=>m i=true)
def earlier {n:ℕ} (m:Fin n→Bool) (j:ℕ):Finset (Fin n):=(active m).filter (fun i=>i.val<j)
def before {n:ℕ} (m:Fin n→Bool) (j:ℕ):ℕ:=(earlier m j).card

theorem strict {n:ℕ} (m:Fin n→Bool) {i:Fin n} (on:i∈active m) {j:ℕ} (lt_:i.val<j):
    before m i.val<before m j:=by
  apply Finset.card_lt_card;apply Finset.ssubset_iff_subset_ne.mpr
  constructor
  · intro k hk;obtain ⟨live,low⟩:=Finset.mem_filter.mp hk
    exact Finset.mem_filter.mpr ⟨live,low.trans lt_⟩
  · intro eq_;have hit:i∈earlier m j:=Finset.mem_filter.mpr ⟨on,lt_⟩
    rw [←eq_] at hit;exact (Nat.lt_irrefl _) (Finset.mem_filter.mp hit).2

theorem entire {n:ℕ} (m:Fin n→Bool):before m n=(active m).card:=by
  unfold before earlier;congr 1;exact Finset.filter_true_of_mem (fun i _=>i.isLt)

def rank {n:ℕ} (m:Fin n→Bool) (i:active m):Fin (active m).card:=
  ⟨before m i.val.val,entire m ▸ strict m i.property i.val.isLt⟩

theorem rank_injective {n:ℕ} (m:Fin n→Bool):Function.Injective (rank m):=by
  intro a b eq_;have eqv:=congrArg Fin.val eq_;change before m a.val.val=before m b.val.val at eqv
  rcases Nat.lt_trichotomy a.val.val b.val.val with ab|same|ba
  · exact False.elim ((strict m a.property ab).ne eqv)
  · exact Subtype.ext (Fin.ext same)
  · exact False.elim ((strict m b.property ba).ne eqv.symm)

def ordinal {n:ℕ} (m:Fin n→Bool):active m≃Fin (active m).card:=Equiv.ofBijective (rank m)
  ((Fintype.bijective_iff_injective_and_card _).mpr ⟨rank_injective m,by simp⟩)

def select {n:ℕ} (m:Fin n→Bool) (j:Fin (active m).card):Fin n:=((ordinal m).symm j).val

theorem select_value {n:ℕ} (m:Fin n→Bool) (j:Fin (active m).card):
    before m (select m j).val=j.val:=congrArg Fin.val ((ordinal m).apply_symm_apply j)

theorem hits {n:ℕ} (m:Fin n→Bool) (j:Fin (active m).card) (i:Fin n):
    m i=true ∧ before m i.val=j.val ↔ i=select m j:=by
  constructor
  · rintro ⟨on,where_⟩;let a:active m:=⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,on⟩⟩
    have eq_:ordinal m a=j:=Fin.ext where_;exact congrArg Subtype.val ((ordinal m).eq_symm_apply.mpr eq_)
  · rintro rfl;exact ⟨(Finset.mem_filter.mp ((ordinal m).symm j).property).2,select_value m j⟩

theorem sum_before {n:ℕ} (m:Fin n→Bool) (j:ℕ):
    (∑i:Fin n,if m i=true ∧ i.val<j then 1 else 0)=before m j:=by
  simp only [Finset.sum_boole,Nat.cast_id,before,earlier,active,Finset.filter_filter]

theorem sum_select {n:ℕ} (m:Fin n→Bool) (j:Fin (active m).card):
    (∑i:Fin n,if m i=true ∧ before m i.val=j.val then i.val else 0)=(select m j).val:=by
  simp only [hits,Finset.sum_ite_eq',Finset.mem_univ,if_true]

section
variable {α:Type} (s:α→Word) (n:α→ℕ) (m:(x:α)→Fin (n x)→Bool)

theorem bit_ (ix:(x:α)→Fin (n x)) (data_:Computes s (fun x=>List.ofFn (m x))) (key:N s (fun x=>(ix x).val)):
    Computes s (fun x=>[m x (ix x)]):=by
  have inside (x:α):(ix x).val<(List.ofFn (m x)).length:=by simpa only [List.length_ofFn] using (ix x).isLt
  apply (UniformStream.Raster.read_bit s (fun x=>(ix x).val) (fun x=>List.ofFn (m x))
    (NativeValueOracle.Capped.totalize key) (NativeValueOracle.Capped.totalize data_) inside).computes.congr
  intro x;rw [List.getElem?_eq_getElem (inside x)];simp only [Option.getD_some,List.getElem_ofFn]

theorem prefix_ (j:α→ℕ) (pos:∀x,0<n x) (size:N s n) (key:N s j)
    (data_:Computes s (fun x=>List.ofFn (m x))):N s (fun x=>before (m x) (j x)):=by
  let row:=fun p:Σx,Fin (n x)=>pair (s p.1) (tally p.2.val)
  have old:Computes row (s∘Sigma.fst):=(copy row).computes.first
  have idx:N row (fun p=>p.2.val):=(copy row).computes.second
  have active_:=bit_ row (n∘Sigma.fst) (fun p=>m p.1) Sigma.snd (old.then_ (data_.reindex Sigma.fst)) idx
  have cut:=lt_ idx (old.then_ (key.reindex Sigma.fst))
  let val:=fun (x:α) (i:Fin (n x))=>if m x i=true ∧ i.val<j x then 1 else 0
  have field_:N row (fun p=>val p.1 p.2):=by
    apply (chooseN active_ (chooseN cut (const row 1) (const row 0)) (const row 0)).congr
    intro p;simp only [val,decide_eq_true_eq];by_cases h:m p.1 p.2=true <;>simp [h]
  exact (sumFin s n val pos size field_).congr (fun x=>congrArg tally (sum_before (m x) (j x)))

def padded {a:ℕ} (u:Fin a→Bool):Fin (a+1)→Bool:=Fin.lastCases false u

theorem all_prefix (j:α→ℕ) (size:N s n) (key:N s j) (data_:Computes s (fun x=>List.ofFn (m x))):
    N s (fun x=>before (m x) (j x)):=by
  have raw:Computes s (fun x=>List.ofFn (padded (m x))):=by
    apply (data_.append (constant s [false]).computes).congr;intro x
    rw [List.ofFn_succ'];simp [padded]
  apply (prefix_ s (fun x=>n x+1) (fun x=>padded (m x)) j (fun _=>Nat.succ_pos _)
    (plus size (const s 1)) key raw).congr
  intro x;apply congrArg tally
  change before (padded (m x)) (j x)=before (m x) (j x)
  rw [←sum_before,←sum_before,Fin.sum_univ_castSucc];simp [padded]

theorem select_ (j:(x:α)→Fin (active (m x)).card) (size:N s n) (key:N s (fun x=>(j x).val))
    (data_:Computes s (fun x=>List.ofFn (m x))):N s (fun x=>(select (m x) (j x)).val):=by
  have pos (x:α):0<n x:=Nat.zero_lt_of_lt (select (m x) (j x)).isLt
  let row:=fun p:Σx,Fin (n x)=>pair (s p.1) (tally p.2.val)
  have old:Computes row (s∘Sigma.fst):=(copy row).computes.first
  have idx:N row (fun p=>p.2.val):=(copy row).computes.second
  have raw:=old.then_ (data_.reindex Sigma.fst)
  have active_:=bit_ row (n∘Sigma.fst) (fun p=>m p.1) Sigma.snd raw idx
  have ord:=prefix_ row (n∘Sigma.fst) (fun p=>m p.1) (fun p=>p.2.val) (fun p=>pos p.1) (old.then_ (size.reindex Sigma.fst)) idx raw
  have flag:=equals ord (old.then_ (key.reindex Sigma.fst))
  let val:=fun (x:α) (i:Fin (n x))=>if m x i=true ∧ before (m x) i.val=(j x).val then i.val else 0
  have field_:N row (fun p=>val p.1 p.2):=by
    apply (chooseN active_ (chooseN flag idx (const row 0)) (const row 0)).congr
    intro p;simp only [val,Function.comp_apply,decide_eq_true_eq];by_cases h:m p.1 p.2=true <;>simp [h]
  exact (sumFin s n val pos size field_).congr (fun x=>congrArg tally (sum_select (m x) (j x)))
end
end Paper7.MainUniform.FilterRank
#print axioms Paper7.MainUniform.FilterRank.ordinal
#print axioms Paper7.MainUniform.FilterRank.all_prefix
#print axioms Paper7.MainUniform.FilterRank.select_
