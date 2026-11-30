import Paper7.NormalBarrierPinnedNetwork
import Paper7.FinitePrecisionExposingCapacity

/-! The private-pin occurrence network has precisely one additional
variable occurrence besides its original neighbours. The actual
physical mesh reserve can therefore use the unpinned maximum degree
plus one, independent of signs and table entries. -/

noncomputable section
namespace Paper7.NormalBarrier.PinnedHost
open DNNF Crossing Records Finset
open scoped BigOperators
variable {I:Type} [Fintype I] [LinearOrder I] (G:Graph I)

def makeEdge (i:I) (j:G.adj i) : Edge G :=
  if o:i<j.val then ⟨(i,j.val),mem_filter.mpr ⟨mem_univ _,o,j.property⟩⟩
  else ⟨(j.val,i),mem_filter.mpr ⟨mem_univ _,lt_of_le_of_ne (le_of_not_gt o)
    (fun e=>G.loopless i (by have eq:j.val=i:=e; simpa only [eq] using j.property)),G.symm j.property⟩⟩

def neighbor (i:I) (j:G.adj i) : Port G (.inl i) :=
  ⟨(.inr (makeEdge G i j,decide (¬i<j.val)),false),by
    by_cases lt:i<j.val <;> simp [own,varAt,endpoint,makeEdge,lt]⟩

def copies (i:I) : Option (G.adj i)→Port G (.inl i)
  | none => pinCopy G i
  | some j => neighbor G i j

theorem copies_onto (i:I) : Function.Surjective (copies G i) := by
  rintro ⟨⟨w,b⟩,h⟩
  cases b with
  | true => exact Sum.noConfusion h
  | false =>
    have h' : varAt G w=i := Sum.inl.inj h
    subst i
    rcases w with v|⟨⟨⟨u,v⟩,mem⟩,b⟩
    · exact ⟨none,rfl⟩
    · obtain ⟨lt,adj⟩:= (mem_filter.mp mem).2
      cases b with
      | false =>
        refine ⟨some ⟨v,adj⟩,Subtype.ext ?_⟩
        simp [copies,neighbor,makeEdge,varAt,endpoint,lt]
      | true =>
        refine ⟨some ⟨u,G.symm adj⟩,Subtype.ext ?_⟩
        simp [copies,neighbor,makeEdge,varAt,endpoint,not_lt.mpr lt.le]

theorem unit_onto (i:I) : Function.Surjective (fun _:Unit=>unitCopy G i) := by
  rintro ⟨⟨w,b⟩,h⟩
  cases b with
  | false => exact Sum.noConfusion h
  | true =>
    rcases w with v|⟨e,b⟩
    · obtain rfl : v=i := Sum.inl.inj (Sum.inr.inj h)
      exact ⟨(),rfl⟩
    · exact Sum.noConfusion (Sum.inr.inj h)

theorem edge_onto (e:Edge G) : Function.Surjective (edgeCopy G e) := by
  rintro ⟨⟨w,b⟩,h⟩
  cases b with
  | false => exact Sum.noConfusion h
  | true =>
    rcases w with v|⟨f,b⟩
    · exact Sum.noConfusion (Sum.inr.inj h)
    · obtain rfl : f=e := Sum.inr.inj (Sum.inr.inj h)
      exact ⟨b,rfl⟩

theorem degree_bound (Δ:ℕ) (hd:∀i,(G.adj i).card≤Δ) (v:Site G) :
    Fintype.card (Port G v)≤max 2 (Δ+1) := by
  rcases v with i|i|e
  · have h:=Fintype.card_le_of_surjective _ (copies_onto G i)
    simp only [Fintype.card_option,Fintype.card_coe] at h
    exact h.trans ((Nat.add_le_add_right (hd i) 1).trans (le_max_right ..))
  · have h:=Fintype.card_le_of_surjective _ (unit_onto G i)
    simp only [Fintype.card_unit] at h
    omega
  · have h:=Fintype.card_le_of_surjective _ (edge_onto G e)
    simp only [Fintype.card_bool] at h
    omega

theorem size_bound (Δ:ℕ) (hd:∀i,(G.adj i).card≤Δ) :
    2*Fintype.card (Wire G)≤2*(Fintype.card I+Fintype.card I*Δ) := by
  rw [wire_number]
  have h:=edge_halves G Δ hd
  omega

end Paper7.NormalBarrier.PinnedHost

#print axioms Paper7.NormalBarrier.PinnedHost.degree_bound
#print axioms Paper7.NormalBarrier.PinnedHost.size_bound
