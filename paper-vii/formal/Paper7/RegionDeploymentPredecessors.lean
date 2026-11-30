import Paper7.RegionDeploymentOrder
/-! Every legal lookup in the growing file finds the one previously
written complete word for precisely that predecessor interface. -/
noncomputable section
namespace Paper7.RegionHierarchy.Deployment
open NativeDfsControl.Files NativeDfsLeaf
namespace Source
abbrev Values (x:Source):=(v j:ℕ)→Cell (x.region v)
def number (xs:Word):ℕ:=NativeJetBinaryPower.exponent xs.reverse

theorem recover (xs:Word):number xs<2^xs.length ∧ MaskFile.mask xs.length (number xs)=xs:=by
  induction xs with
  | nil=>exact ⟨by decide,rfl⟩
  | cons b xs ih=>
    have sum:number (b::xs)=2*number xs+(if b then 1 else 0):=by
      change NativeJetBinaryPower.exponent (b::xs).reverse=_
      rw [List.reverse_cons,NativeJetBinaryPower.exponent_snoc];rfl
    rw [List.length_cons,pow_succ,sum]
    constructor
    · cases b <;>simp only [Bool.false_eq_true,if_false,if_true] <;> omega
    · rw [MaskFile.mask,BitStream.low]
      have digit:decide ((2*number xs+(if b then 1 else 0))%2=1)=b:=by
        cases b <;>simp only [Bool.false_eq_true,if_false,if_true] <;> simp
      have half:(2*number xs+(if b then 1 else 0))/2=number xs:=by cases b <;>simp;omega
      rw [digit,half];exact congrArg (b::·) ih.2

def slot_ (x:Source) (f:x.Values) (t:ℕ):Key x.limit×Word:=
  (x.keyAt (x.vertex t) (x.cursor t),(f (x.vertex t) (x.cursor t)).file)
def earlier (x:Source) (f:x.Values) (t:ℕ):Sheet x.limit:=(List.range t).map (x.slot_ f)
def expected (x:Source) (f:x.Values) (k:Key x.limit):Word:=(f k.vertex (number k.ports)).file
def legal (x:Source) (v:ℕ) (k:Key x.limit):Prop:=
  k.vertex∈(x.region v).successors ∧ k.vertex<v ∧ k.ports.length=(x.region k.vertex).ports

theorem append_slot (x:Source) (f:x.Values) (t:ℕ):x.earlier f (t+1)=x.earlier f t++[x.slot_ f t]:=by
  rw [earlier,List.range_succ,List.map_append,List.map_singleton];rfl

theorem label_unique (x:Source) (f:x.Values) {j t:ℕ} (jt:j<x.total) (tt:t<x.total)
    (eq:(x.slot_ f j).1=(x.slot_ f t).1):j=t:=by
  obtain ⟨v,k⟩:=x.key_injective (x.current_live jt) (x.current_live tt) (x.position j).2 (x.position t).2 eq
  have a:=(x.position j).1;have b:=(x.position t).1
  rw [v,k] at a;exact a.symm.trans b

theorem stored (x:Source) (f:x.Values) {j t:ℕ} (within:t≤x.total) (sent:j<t):
    fetched (x.slot_ f j).1 (x.earlier f t)=(x.slot_ f j).2:=by
  induction t with
  | zero=>omega
  | succ t ih=>
    have ok:t<x.total:=by omega
    rw [append_slot,fetched_append]
    by_cases last_:j=t
    · subst j;rw [if_pos rfl,←List.nil_append (x.slot_ f t).2];congr 1
      apply fresh;intro v hv;obtain ⟨h,hh,rfl⟩:=List.mem_map.mp hv
      exact fun e=>Nat.ne_of_gt (List.mem_range.mp hh) (x.label_unique f ok ((List.mem_range.mp hh).trans ok) e)
    · have distinct:(x.slot_ f j).1≠(x.slot_ f t).1:=fun h=>last_ (x.label_unique f (sent.trans_le within) ok h)
      rw [if_neg distinct,List.append_nil];exact ih (by omega) (by omega)

theorem at_predecessor (x:Source) (f:x.Values) {j:ℕ} (jt:j<x.total) (k:Key x.limit) (ok:x.legal (x.vertex j) k):
    fetched k (x.earlier f j)=x.expected f k:=by
  let v:=k.vertex;let p:=number k.ports;let i:=x.offset v+p
  have bounds:=recover k.ports
  have val_:p<x.entries v:=by change _<2^(x.region k.vertex).ports;rw [←ok.2.2];exact bounds.1
  have now:i<x.offset (v+1):=by change x.offset v+p<x.offset v+x.entries v;omega
  have v0:x.vertex i=v:=x.locate (Nat.le_add_right ..) now
  have j0:x.cursor i=p:=by rw [cursor,v0];exact Nat.add_sub_cancel_left ..
  have before:i<j:=now.trans_le ((x.strict_offset.monotone (show v+1≤x.vertex j from ok.2.1)).trans (x.between j).1)
  have same:(x.slot_ f i).1=k:=by
    change x.keyAt (x.vertex i) (x.cursor i)=k;rw [v0,j0]
    cases k with
    | mk name bits numbered room=>
      have name_:v%2^x.limit=v:=Nat.mod_eq_of_lt numbered
      have word_:MaskFile.mask (x.region v).ports p=bits:=by change MaskFile.mask _ (number bits)=bits;rw [←ok.2.2];exact bounds.2
      unfold keyAt;congr
  have found:=x.stored f (Nat.le_of_lt jt) before
  rw [same] at found;apply found.trans
  change (f (x.vertex i) (x.cursor i)).file=(f v p).file;rw [v0,j0]

end Source
end Paper7.RegionHierarchy.Deployment
#print axioms Paper7.RegionHierarchy.Deployment.Source.at_predecessor
