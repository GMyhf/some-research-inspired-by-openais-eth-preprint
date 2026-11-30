import SharpFlowerNormalize
import SharpFlowerWinnerRaw

noncomputable section
namespace ETHSharpOuter.SparseDfs.Flower
open Paper7 Paper7.NativeDfsControl Paper7.NativeDfsControl.Files
open Paper7.NativeDfsControl.Exchange.Controller
open Paper7.CircuitLanguages Paper7.CircuitLanguages.Preparation Paper7.ReductionLanguages

private theorem normBoot :
    Prints (fun x : NormInput=>records x.rows) (fun x=>x.live 0) := by
  let s := fun x : NormInput=>records x.rows
  have d := copy s
  apply (d.both (d.both ((constant s (tally 0)).both (constant s [])))).congr
  intro x
  rfl

private theorem normOutput :
    Prints (fun x : NormInput=>pair (x.live x.rows.length) (records x.rows))
      (fun x=>records (x.acc x.rows.length)) := by
  have p : Prints (fun x : NormInput=>pair (x.live x.rows.length) (records x.rows))
    (fun x=>x.live x.rows.length) := fst_ _ _
  exact p.second.second.second

/-- Fixed retained-row normalizer, initialized and projected from/to
actual serialized row files. The original raw rows stay occupied during
the real nested scan. -/
theorem actual_normalize_rows :
    ∃ Z : Decider, ∃ o : Fin Z.k, ∃ C c K e : ℕ, ∃ T W : NormInput→ℕ→ℕ,
      ∀ x : NormInput,
      let P := C*((records x.rows).length+(x.live x.rows.length).length+1)^c
      let F := K*((x.live 0).length+(x.live x.rows.length).length+1)^e
      ∃ t≤P+F+spent x.live (T x) x.rows.length,
        FileCall.Returns Z o (Fields.word (records x.rows)) (Fields.word (records (x.acc x.rows.length))) t
         (P+max F (spaceAt x.live (W x) x.rows.length)) := by
  obtain ⟨D,d,K,e,T,W,go⟩ := actual_normalize
  obtain ⟨Z,o,C,c,r⟩ := callback normBoot normOutput D d
  refine ⟨Z,o,C,c,K,e,T,W,?_⟩
  intro x
  obtain ⟨t,ht,ret⟩ := go x
  obtain ⟨u,hu,done_⟩ := r x t _ ret
  exact ⟨u,by omega,done_⟩

structure NormalizeChildren where
  n : ℕ
  fuel : ℕ
  left : List (Finset (Fin n))
  right : List (Finset (Fin n))
  lp : 0<left.length
  rp : 0<right.length

namespace NormalizeChildren

def a (x : NormalizeChildren) : NormInput := ⟨x.n,x.left,x.lp⟩
def b (x : NormalizeChildren) : NormInput := ⟨x.n,x.right,x.rp⟩

def input (x : NormalizeChildren) : Word :=
  pair (tally x.fuel) (pair (records x.left) (records x.right))
def mid (x : NormalizeChildren) : Word :=
  pair (tally x.fuel) (pair (records (x.a.acc x.a.rows.length)) (records x.right))
def output (x : NormalizeChildren) : Word :=
  pair (childFrame x.fuel (records (x.a.acc x.a.rows.length)))
    (childFrame x.fuel (records (x.b.acc x.b.rows.length)))

theorem semantic (x : NormalizeChildren) :
    (x.a.acc x.a.rows.length).Nodup ∧ (x.b.acc x.b.rows.length).Nodup ∧
    ∀ C : Finset (Fin x.n),
      (C∈x.a.acc x.a.rows.length ↔ C∈x.left ∧ ∀ D∈x.left, ¬D ⊂ C) ∧
      (C∈x.b.acc x.b.rows.length ↔ C∈x.right ∧ ∀ D∈x.right, ¬D ⊂ C) :=
  ⟨x.a.nodup_acc _ le_rfl,x.b.nodup_acc _ le_rfl,fun C=>⟨x.a.exact_minimal C,x.b.exact_minimal C⟩⟩

/-- Genuine fixed ordinary composition: normalize left and right in
sequence, then copy exactly the input child fuel into both packets. -/
theorem both_children :
    ∃ Z : Decider, ∃ o : Fin Z.k, ∃ T W : NormalizeChildren→ℕ,
      ∀ x : NormalizeChildren,
        ∃ t≤T x, FileCall.Returns Z o (Fields.word x.input) (Fields.word x.output) t (W x) := by
  obtain ⟨D,d,C,c,K,e,time,radius,go⟩ := actual_normalize_rows
  have lprep : Prints input (fun x=>records x.left) := (snd_ _ _).first
  have lpost : Prints (fun x : NormalizeChildren=>pair (records (x.a.acc x.a.rows.length)) x.input) mid := by
    have f : Prints (fun x : NormalizeChildren=>pair (records (x.a.acc x.a.rows.length)) x.input)
        (fun x=>records (x.a.acc x.a.rows.length)) := fst_ _ _
    have s : Prints (fun x : NormalizeChildren=>pair (records (x.a.acc x.a.rows.length)) x.input)
        (fun x=>x.input) := snd_ _ _
    exact s.first.both (f.both s.second.second)
  have rprep : Prints mid (fun x=>records x.right) := (snd_ _ _).second
  have rpost : Prints (fun x : NormalizeChildren=>pair (records (x.b.acc x.b.rows.length)) x.mid) output := by
    have f : Prints (fun x : NormalizeChildren=>pair (records (x.b.acc x.b.rows.length)) x.mid)
        (fun x=>records (x.b.acc x.b.rows.length)) := fst_ _ _
    have s : Prints (fun x : NormalizeChildren=>pair (records (x.b.acc x.b.rows.length)) x.mid)
        (fun x=>x.mid) := snd_ _ _
    exact (s.first.both s.second.first).both (s.first.both f)
  obtain ⟨L,l,B,b_,left_⟩ := callback lprep lpost D d
  obtain ⟨R,r,A,a_,right_⟩ := callback rprep rpost D d
  let cost (x : NormInput) :=
    C*((records x.rows).length+(x.live x.rows.length).length+1)^c+
      K*((x.live 0).length+(x.live x.rows.length).length+1)^e+spent x.live (time x) x.rows.length
  let cap (x : NormInput) :=
    C*((records x.rows).length+(x.live x.rows.length).length+1)^c+
      max (K*((x.live 0).length+(x.live x.rows.length).length+1)^e)
        (spaceAt x.live (radius x) x.rows.length)
  let lb (x : NormalizeChildren) := B*(x.input.length+(records (x.a.acc x.a.rows.length)).length+1)^b_
  let rb (x : NormalizeChildren) := A*(x.mid.length+(records (x.b.acc x.b.rows.length)).length+1)^a_
  refine ⟨call L l R,slot l r,
    fun x=>lb x+cost x.a+1+rb x+cost x.b,
    fun x=>max (lb x+cap x.a) (rb x+cap x.b),?_⟩
  intro x
  obtain ⟨t,ht,tl⟩ := go x.a
  obtain ⟨u,hu,tr⟩ := go x.b
  obtain ⟨s,hs,ls⟩ := left_ x t (cap x.a) tl
  obtain ⟨v,hv,rs⟩ := right_ x u (cap x.b) tr
  obtain ⟨z,hz,joined⟩ := FileCall.executed L l R r _ _ _ s v _ _ ls rs
  refine ⟨z,?_,joined⟩
  change t≤cost x.a at ht
  change u≤cost x.b at hu
  change s≤lb x+t at hs
  change v≤rb x+u at hv
  change z≤lb x+cost x.a+1+rb x+cost x.b
  omega
end NormalizeChildren

#print axioms NormalizeChildren.both_children
end ETHSharpOuter.SparseDfs.Flower

