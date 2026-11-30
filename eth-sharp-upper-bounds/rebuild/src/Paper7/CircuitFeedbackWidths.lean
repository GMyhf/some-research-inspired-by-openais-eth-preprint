import Paper7.CircuitFeedbackDiscover
import Paper7.CircuitFeedbackRankBank

namespace Paper7.CircuitBlocks.Feedback.Matrix
open Boundary Boundary.Source CircuitLanguages.Relativized

def near (p:Graph w g) (X:Cut w g) (s:Signal w g) (i:ℕ):Bool:=
  if h:i<w then connected p X s (.inl ⟨i,h⟩) && !X (.inl ⟨i,h⟩) else false

theorem near_iff (p:Graph w g) (X:Cut w g) (s:Signal w g) (i:Fin w):
    near p X s i.val=true↔X (.inl i)=false ∧ label p X (.inl i)=label p X s:=by
  simp only [near,dif_pos i.isLt,Bool.and_eq_true,Bool.not_eq_true',label_iff]
  exact ⟨fun ⟨c,x⟩=>⟨x,flip p X c⟩,fun ⟨x,c⟩=>⟨flip p X c,x⟩⟩

theorem local_width (p:Graph w g) (X:Cut w g) (s:Signal w g):
    CompactRank.count (near p X s) w=Fintype.card ((splitGraph p X).Priv (label p X s)):=by
  let e:(splitGraph p X).Priv (label p X s)≃Fin (CompactRank.count (near p X s) w):=
    (Equiv.subtypeEquivRight (fun i=>(near_iff p X s i).symm)).trans (Ordinal.numbering _ _)
  simpa only [Fintype.card_fin] using (Fintype.card_congr e).symm

theorem every_width (p:Graph w g) (X:Cut w g) (h:ℕ):
    (∀s:Signal w g,CompactRank.count (near p X s) w≤h)↔ ∀b,Fintype.card ((splitGraph p X).Priv b)≤h:=by
  constructor
  · intro all_ b
    by_cases present:∃i:Fin w,i∈freeList p X b
    · obtain ⟨i,mem_⟩:=present;obtain ⟨_,eq⟩:=(free_mem ..).mp mem_;rw [←eq,←local_width];exact all_ (.inl i)
    · have zero:freeList p X b=[]:=List.eq_nil_iff_forall_not_mem.mpr (fun i hi=>present ⟨i,hi⟩)
      rw [free_size,zero,List.length_nil];omega
  · intro bound s;rw [local_width];exact bound _

def nameConnection (p:Graph w g) (X:Cut w g) (i j:ℕ):Bool:=
  if a:i<w+g then if b:j<w+g then connected p X (unrank ⟨i,a⟩) (unrank ⟨j,b⟩) else false else false

theorem numbered_cell (p:Graph w g) (X:Cut w g) (s t:Signal w g):
    nameConnection p X (addr s) (addr t)=connected p X s t:=by
  rw [nameConnection,dif_pos (addr_lt s),dif_pos (addr_lt t),unrank_addr,unrank_addr]

def freeBits (p:Graph w g) (X:Cut w g) (i j:ℕ):Bool:=nameConnection p X i j && !encodedCut X j

theorem numeric_count (p:Graph w g) (X:Cut w g) (s:Signal w g):
    CompactRank.count (freeBits p X (addr s)) w=CompactRank.count (near p X s) w:=by
  have eq (n:ℕ) (h:n≤w):CompactRank.count (freeBits p X (addr s)) n=CompactRank.count (near p X s) n:=by
    induction n with
    | zero=>rfl
    | succ n ih=>
      have lt:n<w:=h
      let i:Fin w:=⟨n,lt⟩
      have num:addr (g:=g) (.inl i)=n:=rfl
      have bit:=numbered_cell p X s (.inl i);rw [num] at bit
      have raw:=encoded X (.inl i);rw [num] at raw
      simp only [CompactRank.count,ih (by omega),freeBits,bit,raw,near,dif_pos lt]
      rfl
  exact eq w le_rfl

theorem numeric_test (p:Graph w g) (S:Finset (Signal w g)) (h:ℕ):
    (∀i:Fin (w+g),CompactRank.count (freeBits p (mask S) i.val) w≤h)↔accepts p h S=true:=by
  rw [accepts_iff,←every_width]
  constructor
  · intro bound s;rw [←numeric_count];exact bound ⟨addr s,addr_lt s⟩
  · intro bound i
    have eq:=numeric_count p (mask S) (unrank i);rw [addr_unrank] at eq
    rw [eq];exact bound _

end Paper7.CircuitBlocks.Feedback.Matrix
#print axioms Paper7.CircuitBlocks.Feedback.Matrix.numeric_test

