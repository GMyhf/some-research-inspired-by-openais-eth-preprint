import Paper7.NormalBarrierDecodeFile

/-! The physical decoder's actual output list has exactly the original
witnesses, each as its complete w-bit word. Its count equals its list
length; hence the promised case has no duplicate output records. -/
noncomputable section
namespace Paper7.NormalBarrier.Isolation.DecodeFile
open NativeDfsControl NativeDfsControl.Files OwnedLocals
open scoped Classical

def serialized {w:ℕ} (A : Witness w) : Word:=List.ofFn (fun i=>decide (i∈A))
theorem serialized_injective (w:ℕ) : Function.Injective (@serialized w) := by
  intro A B same
  have eq_:=List.ofFn_injective same
  ext i
  simpa only [decide_eq_decide] using congrFun eq_ i

def Input.decoded (a : Input) (r : Fin a.p) : Witness a.w:=Finset.univ.filter (fun j=>a.rows j r=true)

theorem Input.spelled (a : Input) (r : Fin a.p) : a.word r=serialized (a.decoded r) := by
  unfold Input.word serialized Input.decoded
  apply congrArg List.ofFn
  funext j
  cases h:a.rows j r <;>simp [h]

theorem filtered_size (xs : List α) (pred : α→Bool) :
    (xs.filter pred).length=(Sampling.File.ones (xs.map pred)).length := by
  induction xs with
  | nil=>rfl
  | cons x xs ih=>cases h:pred x <;>simp only [List.filter_cons,List.map_cons,h,Bool.false_eq_true,if_false,if_true,Sampling.File.ones,List.flatMap_cons,List.nil_append,List.length_cons,List.singleton_append] at * <;>omega

theorem Input.size (a : Input) : a.answers.length=a.count := by
  rw [Input.answers,List.length_map,Input.buckets,filtered_size]
  change (Sampling.File.ones ((List.finRange a.p).map a.main)).length=(Sampling.File.ones (List.ofFn a.main)).length
  rw [←List.ofFn_eq_map]

variable {E S : Type} [Fintype E] [Fintype S] [DecidableEq S] {w : ℕ}
def query (H : Model E S w) (p : ℕ) : Input where
  p:=p
  w:=w
  main r:=decide (fold (OwnedIsolation.rootVector H p) p r.val≠0)
  rows j r:=decide (fold (OwnedIsolation.rootVector (pin H j) p) p r.val≠0)

theorem decoded (H : Model E S w) (p : ℕ) (r : Fin p) :
    (query H p).decoded r=OwnedIsolation.decode (OwnedIsolation.bitRows H p) r.val := by
  ext j
  simp only [Input.decoded,query,Finset.mem_filter,Finset.mem_univ,true_and,decide_eq_true_eq,
    OwnedIsolation.decode,OwnedIsolation.bitRows,Vector.getElem_ofFn,OwnedIsolation.observed,Finset.mem_range,r.isLt]
  rfl

theorem live (H : Model E S w) (W : Finset (Witness w))
    (odd : ∀A∈W,Odd (extensions H A).card) (no : ∀A∉W,(extensions H A).card=0)
    {p:ℕ} (pos:0<p) (inj:Set.InjOn (fun A:Witness w=>code A%p) (W:Set _)) (r:Fin p) :
    (query H p).main r=true ↔ r.val∈residues W p := by
  have eq_ : OwnedIsolation.observed H p=residues W p:=
    (OwnedIsolation.observed_eq H W odd no pos).trans (all_odd_of_separated W pos inj)
  have same : r.val∈OwnedIsolation.observed H p ↔ r.val∈residues W p:=by rw [eq_]
  simpa only [query,decide_eq_true_eq,OwnedIsolation.observed,Finset.mem_filter,Finset.mem_range,r.isLt,true_and] using same

theorem each (H : Model E S w) (W : Finset (Witness w))
    (odd : ∀A∈W,Odd (extensions H A).card) (no : ∀A∉W,(extensions H A).card=0)
    {p:ℕ} (pos:0<p) (inj:Set.InjOn (fun A:Witness w=>code A%p) (W:Set _))
    {r:Fin p} (on:(query H p).main r=true) :
    ∃A∈W,code A%p=r.val ∧ (query H p).word r=serialized A := by
  obtain ⟨A,member,hash⟩:=Finset.mem_image.mp ((live H W odd no pos inj r).mp on)
  refine ⟨A,member,hash,?_⟩
  rw [Input.spelled,decoded,←hash,OwnedIsolation.decode_exact H W odd no pos inj member]

theorem members (H : Model E S w) (W : Finset (Witness w))
    (odd : ∀A∈W,Odd (extensions H A).card) (no : ∀A∉W,(extensions H A).card=0)
    {p:ℕ} (pos:0<p) (inj:Set.InjOn (fun A:Witness w=>code A%p) (W:Set _)) (word : Word) :
    word∈(query H p).answers ↔ ∃A∈W,word=serialized A := by
  constructor
  · intro member
    obtain ⟨r,hr,eq_⟩:=List.mem_map.mp member
    have on: (query H p).main r=true:=(List.mem_filter.mp hr).2
    obtain ⟨A,inW,_,same⟩:=each H W odd no pos inj on
    exact ⟨A,inW,eq_.symm.trans same⟩
  · rintro ⟨A,inW,rfl⟩
    let r:Fin p:=⟨code A%p,Nat.mod_lt _ pos⟩
    have on:(query H p).main r=true:=(live H W odd no pos inj r).mpr (Finset.mem_image_of_mem _ inW)
    apply List.mem_map.mpr
    refine ⟨r,List.mem_filter.mpr ⟨List.mem_finRange _,on⟩,?_⟩
    rw [Input.spelled,decoded]
    exact congrArg serialized (OwnedIsolation.decode_exact H W odd no pos inj inW)

theorem count (H : Model E S w) (W : Finset (Witness w))
    (odd : ∀A∈W,Odd (extensions H A).card) (no : ∀A∉W,(extensions H A).card=0)
    {p:ℕ} (pos:0<p) (inj:Set.InjOn (fun A:Witness w=>code A%p) (W:Set _)) :
    (query H p).count=W.card := by
  change (BestRowFile.record H p).score=W.card
  rw [BestRowFile.score,OwnedIsolation.observed_eq H W odd no pos,all_odd_of_separated W pos inj]
  exact Finset.card_image_iff.mpr inj

theorem outputs (H : Model E S w) (W : Finset (Witness w))
    (odd : ∀A∈W,Odd (extensions H A).card) (no : ∀A∉W,(extensions H A).card=0)
    {p:ℕ} (pos:0<p) (inj:Set.InjOn (fun A:Witness w=>code A%p) (W:Set _)) :
    (query H p).count=W.card ∧ (query H p).answers.toFinset=W.image serialized ∧
      (query H p).answers.Nodup := by
  have same:(query H p).answers.toFinset=W.image serialized:=by
    ext word
    simp only [List.mem_toFinset,Finset.mem_image]
    exact (members H W odd no pos inj word).trans (by simp only [eq_comm])
  have cardinal:(query H p).answers.toFinset.card=(query H p).answers.length:=by
    rw [same,Finset.card_image_of_injective W (serialized_injective w),Input.size,count H W odd no pos inj]
  exact ⟨count H W odd no pos inj,same,
    (Multiset.toFinset_card_eq_card_iff_nodup (m:=(⟦(query H p).answers⟧:Multiset Word))).mp cardinal⟩

end Paper7.NormalBarrier.Isolation.DecodeFile
#print axioms Paper7.NormalBarrier.Isolation.DecodeFile.outputs
