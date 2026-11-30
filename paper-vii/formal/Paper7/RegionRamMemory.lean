import Paper7.RegionRamAddress
/-! A growing bank for the original regional outputs. A slot contains
every bit of its signed file, including zeros. Writes preserve all other
interfaces, and the dependency order suffices for every physical read. -/
noncomputable section
namespace Paper7.RegionHierarchy.Deployment.Ram
open NativeDfsControl.Files NativeDfsLeaf
open Tables (Memory)

theorem field_distinct {U v u j i:ℕ} {xs ys:Word} (a:v≤bound U) (b:u≤bound U)
    (c:j≤bound U) (d:i≤bound U) (eq:byte U v j xs=byte U u i ys):
    v=u ∧ j=i ∧ xs=ys:=by
  have join:=List.cons.inj eq |>.2
  change Tables.field _ v++Tables.field _ j++xs=Tables.field _ u++Tables.field _ i++ys at join
  simp only [List.append_assoc] at join
  have f:=Tables.split_equal _ _ _ _ (by simp only [Tables.field_len]) join
  have g:=Tables.split_equal _ _ _ _ (by simp only [Tables.field_len]) f.2
  have cap:=Nat.lt_size_self (bound U)
  exact ⟨Tables.field_inj _ _ _ (a.trans_lt cap) (b.trans_lt cap) f.1,
    Tables.field_inj _ _ _ (c.trans_lt cap) (d.trans_lt cap) g.1,g.2⟩

def Slot (m:Memory) (U v:ℕ) (pins value:Word):Prop:=
  ∀j:Fin value.length,m (byte U v j.val pins)=value[j]
def store (m:Memory) (U v:ℕ) (pins value:Word):Memory×ℕ:=
  Tables.writeFrom m (fun j=>byte U v j pins) 0 value
def read (m:Memory) (U v:ℕ) (pins:Word) (length:ℕ):Word×ℕ:=
  Tables.readFrom m (fun j=>byte U v j pins) 0 length

theorem read_correct (m:Memory) (U v:ℕ) (pins value:Word) (held:Slot m U v pins value):
    (read m U v pins value.length).1=value:=by
  rw [read,Tables.read_bits];apply List.ext_getElem (by simp)
  intro j h k;simp only [List.getElem_ofFn,Nat.zero_add];exact held ⟨j,k⟩

theorem per_bit (U v j:ℕ) (pins:Word):Tables.price (byte U v j pins)=2*(1+2*(bound U).size+pins.length)+1:=by
  simp only [Tables.price,byte,List.length_cons,List.length_append,Tables.field_len];omega

theorem fee (m:Memory) (U v:ℕ) (pins value:Word):
    (read m U v pins value.length).2=value.length*(2*(1+2*(bound U).size+pins.length)+1) ∧
    (store m U v pins value).2=value.length*(2*(1+2*(bound U).size+pins.length)+1):=
  ⟨Tables.read_price _ _ _ _ _ (fun j=>per_bit U v j pins),Tables.write_price _ _ _ _ _ (fun j=>per_bit U v j pins)⟩

theorem stored (m:Memory) (U v:ℕ) (pins value:Word) (vfit:v≤bound U) (fits:value.length≤bound U):
    Slot (store m U v pins value).1 U v pins value:=by
  intro j;have h:=Tables.write_bits m (fun k=>byte U v k pins) 0 value (by
    intro i k _ hi _ hk same;exact (field_distinct vfit vfit (by omega) (by omega) same).2.1) j
  simpa only [Nat.zero_add] using h

theorem preserves (m:Memory) (U v u:ℕ) (xs ys val old:Word) (a:v≤bound U) (b:u≤bound U)
    (c:val.length≤bound U) (d:old.length≤bound U) (distinct:v≠u ∨ xs≠ys) (h:Slot m U u ys old):
    Slot (store m U v xs val).1 U u ys old:=by
  intro j;apply Eq.trans _ (h j)
  apply Tables.write_other;intro k _ hk same
  obtain ⟨vEq,_,pins⟩:=field_distinct b a (j.isLt.le.trans d) (by omega) same
  exact distinct.elim (fun f=>f vEq.symm) (fun f=>f pins.symm)

def Ready (x:Source) (f:x.Values) (m:Memory) (limit:ℕ):Prop:=
  ∀i, i<limit→let s:=x.slot_ f i;Slot m x.limit s.1.vertex s.1.ports s.2

theorem name_bound (x:Source) (v:ℕ) (live:v<x.rows.length):v≤bound x.limit:=
  (live.le.trans x.all_count).trans (by unfold bound;omega)

theorem occupied (x:Source) (f:x.Values) {t:ℕ} (ok:t<x.total):
    (x.slot_ f t).1.vertex≤bound x.limit ∧ (x.slot_ f t).2.length≤bound x.limit:=by
  let v:=x.vertex t;have live:=x.current_live ok
  have n:(x.slot_ f t).1.vertex=v:=x.named live _
  have out:=x.file_width f live (x.cursor t)
  exact ⟨n ▸ name_bound x v live,out.trans (by unfold bound;omega)⟩

theorem key_ext {U:ℕ} {a b:Key U} (v:a.vertex=b.vertex) (p:a.ports=b.ports):a=b:=by
  cases a;cases b;simp_all

theorem next (x:Source) (f:x.Values) (m:Memory) (t:ℕ) (ok:t<x.total) (h:Ready x f m t):
    let s:=x.slot_ f t;Ready x f (store m x.limit s.1.vertex s.1.ports s.2).1 (t+1):=by
  dsimp only
  let s:=x.slot_ f t;have cap:=occupied x f ok
  intro j before
  by_cases id:j=t
  · subst j;exact stored m _ _ _ _ cap.1 cap.2
  · have jt:j<t:=by omega
    have old:=occupied x f (jt.trans ok)
    have neq:s.1≠(x.slot_ f j).1:=fun e=>id (x.label_unique f ok (jt.trans ok) e).symm
    have fields:s.1.vertex≠(x.slot_ f j).1.vertex ∨ s.1.ports≠(x.slot_ f j).1.ports:=by
      by_contra! same;exact neq (key_ext same.1 same.2)
    exact preserves m _ _ _ _ _ _ _ cap.1 old.1 cap.2 old.2 fields (h j jt)

theorem lookup (x:Source) (f:x.Values) (m:Memory) (t:ℕ) (h:Ready x f m t)
    (k:Key x.limit) (live:k.vertex<x.rows.length) (length:k.ports.length=(x.region k.vertex).ports)
    (before:x.offset k.vertex+Source.number k.ports<t):
    Slot m x.limit k.vertex k.ports (x.expected f k):=by
  let v:=k.vertex;let j:=Source.number k.ports;let i:=x.offset v+j
  have fits:j<x.entries v:=by change j<2^(x.region k.vertex).ports;rw [←length];exact (Source.recover k.ports).1
  have here:x.vertex i=v:=x.locate (Nat.le_add_right ..) (show x.offset v+j<x.offset v+x.entries v from Nat.add_lt_add_left fits _)
  have pin:x.cursor i=j:=by rw [Source.cursor,here];exact Nat.add_sub_cancel_left ..
  have seen:=h i before
  change Slot m x.limit (x.keyAt (x.vertex i) (x.cursor i)).vertex (x.keyAt (x.vertex i) (x.cursor i)).ports
    (f (x.vertex i) (x.cursor i)).file at seen
  rw [here,pin,x.named live] at seen
  have mask:(x.keyAt v j).ports=k.ports:=by change MaskFile.mask (x.region v).ports j=k.ports;rw [←length];exact (Source.recover k.ports).2
  rwa [mask] at seen

theorem earlier (x:Source) (f:x.Values) (m:Memory) (t:ℕ) (ok:t<x.total) (ready:Ready x f m t)
    (k:Key x.limit) (edge:x.legal (x.vertex t) k):
    Slot m x.limit k.vertex k.ports (x.expected f k):=by
  apply lookup x f m t ready k (edge.2.1.trans (x.current_live ok)) edge.2.2
  have fit:Source.number k.ports<x.entries k.vertex:=by
    change _<2^(x.region k.vertex).ports;rw [←edge.2.2];exact (Source.recover _).1
  have lower:x.offset k.vertex+Source.number k.ports<x.offset (k.vertex+1):=Nat.add_lt_add_left fit _
  exact lower.trans_le ((x.strict_offset.monotone edge.2.1).trans (x.between t).1)

end Paper7.RegionHierarchy.Deployment.Ram
#print axioms Paper7.RegionHierarchy.Deployment.Ram.next
#print axioms Paper7.RegionHierarchy.Deployment.Ram.earlier
