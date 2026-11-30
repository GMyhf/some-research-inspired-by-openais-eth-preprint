import Paper7.NormalBarrierSparseWalshCITapeUpdateMass

/-! All trials share one physical sparse dictionary. An entry is keyed
by the seed that generated it and the full frequency. The signed sums
are the current value plus that seed's reconstructed update. -/
noncomputable section
namespace Paper7.NormalBarrier.SparseWalshCI.TrialRows
open QuadraticVerifier QuotientRecovery TraceSlices WalshTape Storage Condenser TapeSeed MomentRows VectorRows GuessRow RankRow
open NativeDfsControl NativeDfsControl.Files NativeBinary MainUniform MainUniform.Numbers
open CircuitLanguages CircuitLanguages.Preparation
open scoped Classical BigOperators

abbrev Key (p:Origin) (t:ℕ):=Fin (seeds p t)×X p.v
def key {p:Origin} {t:ℕ} (a:Key p t):=modelKey p t a.1 a.2
def width (p:Origin) (t:ℕ):=2*tagSize p t+p.v+1
theorem size {p:Origin} {t:ℕ} (a:Key p t):(key a).length=width p t:=by
  simp only [key,modelKey,width,NativeDfsLeaf.Product.pair_size,label_size,ShiftVector.size]
theorem injective (p:Origin) (t:ℕ):Function.Injective (@key p t) := by
  rintro ⟨s,x⟩ ⟨j,y⟩ eq_
  have h:=PermissionBridgeOrdinary.pair_injective eq_
  have sj:s=j:=cell_injective _ _ _ (PermissionBridgeOrdinary.pair_injective h.1).2
  have xy:x=y:=by
    have e:(fun i=>RankReduction.Tape.bit (x i))=(fun i=>RankReduction.Tape.bit (y i)):=List.ofFn_inj.mp h.2
    exact funext (fun i=>Triangular.bit_inj (congrFun e i))
  subst j;subst y;rfl
def code (p:Origin) (t:ℕ):KeyedSums.Code (Key p t):=⟨key,width p t,size,injective p t⟩
def data {p:Origin} (t:ℕ) (xs:List (Key p t×ℤ)):=ScalarRows.data (R p t) (KeyedSums.entries (code p t) xs)
def trial {p:Origin} {t:ℕ} (s:Fin (seeds p t)) (e:X p.v×ℤ):Key p t×ℤ:=((s,e.1),e.2)
def extra {t:ℕ} (c:Case t):List (Key c.origin t×ℤ):=
  (List.finRange (seeds c.origin t)).flatMap (fun s=>(updates c s).map (trial s))
def baseline {p:Origin} (t:ℕ) (xs:List (X p.v×ℤ)):List (Key p t×ℤ):=
  xs.flatMap (fun e=>List.ofFn (fun s:Fin (seeds p t)=>trial s e))
theorem file {t:ℕ} (c:Case t):c.answer=data t (extra c) := by
  simp only [Case.answer,Case.picks,data,ScalarRows.data,KeyedSums.entries,extra,updates,picked,
    List.map_flatMap,List.map_map,Function.comp_def];rfl
theorem data_append {p:Origin} (t:ℕ) (xs ys:List (Key p t×ℤ)):data t (xs++ys)=data t xs++data t ys:=by
  simp only [data,ScalarRows.data,KeyedSums.entries,List.map_append,Scratch.Map.records,List.flatMap_append]
theorem add {I:Type} [DecidableEq I] (i:I) (a b:List (I×ℤ)):
    KeyedSums.sum_ i (a++b)=KeyedSums.sum_ i a+KeyedSums.sum_ i b:=by simp only [KeyedSums.sum_,List.map_append,List.sum_append]
theorem tag_sum {p:Origin} {t:ℕ} (s j:Fin (seeds p t)) (x:X p.v) (xs:List (X p.v×ℤ)):
    KeyedSums.sum_ (s,x) (xs.map (trial j))=(if j=s then KeyedSums.sum_ x xs else 0) := by
  by_cases same:j=s
  · subst j;simp [KeyedSums.sum_,trial,Function.comp_def]
  · simp [KeyedSums.sum_,trial,same,Function.comp_def]
theorem block_sum {A I:Type} [DecidableEq I] (i:I) (xs:List A) (f:A→List (I×ℤ)):
    KeyedSums.sum_ i (xs.flatMap f)=(xs.map (fun a=>KeyedSums.sum_ i (f a))).sum := by
  induction xs with
  | nil=>rfl
  | cons a xs ih=>simp only [List.flatMap_cons,add,List.map_cons,List.sum_cons,ih]
theorem extra_sum {t:ℕ} (c:Case t) (s:Fin (seeds c.origin t)) (x:X c.origin.v):
    KeyedSums.sum_ (s,x) (extra c)=
      Decoding.readUpdate (H c.origin t) (view c.b) s (addresses (c.origin.B t)) (2*c.origin.k) x := by
  rw [←read_updates,extra,block_sum]
  rw [show (List.finRange (seeds c.origin t)).map (fun a=>KeyedSums.sum_ (s,x) ((updates c a).map (trial a)))=
      List.ofFn (fun j=>if j=s then KeyedSums.sum_ x (updates c j) else 0) from by
        rw [List.ofFn_eq_map];apply List.map_congr_left;intro j _;exact tag_sum s j x _]
  rw [List.sum_ofFn,Finset.sum_ite_eq',if_pos (Finset.mem_univ _)]
theorem one {p:Origin} {t:ℕ} (s:Fin (seeds p t)) (x:X p.v) (a:X p.v×ℤ):
    KeyedSums.sum_ (s,x) (List.ofFn (fun j:Fin (seeds p t)=>trial j a))=(if a.1=x then a.2 else 0) := by
  simp only [KeyedSums.sum_,List.map_ofFn,Function.comp_def,List.sum_ofFn,trial,Prod.mk.injEq,ite_and,
    Finset.sum_ite_eq',Finset.mem_univ,if_true]
theorem base_sum {p:Origin} {t:ℕ} (s:Fin (seeds p t)) (x:X p.v) (xs:List (X p.v×ℤ)):
    KeyedSums.sum_ (s,x) (baseline t xs)=KeyedSums.sum_ x xs := by
  rw [baseline,block_sum];unfold KeyedSums.sum_ at *;apply congrArg List.sum;apply List.map_congr_left;intro e _;exact one s x e
theorem represents {t:ℕ} (c:Case t) (xs:List (X c.origin.v×ℤ)) (s:Fin (seeds c.origin t)) (x:X c.origin.v):
    KeyedSums.sum_ (s,x) (baseline t xs++extra c)=KeyedSums.sum_ x xs+
      Decoding.readUpdate (H c.origin t) (view c.b) s (addresses (c.origin.B t)) (2*c.origin.k) x := by
  rw [add,base_sum,extra_sum]
end Paper7.NormalBarrier.SparseWalshCI.TrialRows
#print axioms Paper7.NormalBarrier.SparseWalshCI.TrialRows.represents

