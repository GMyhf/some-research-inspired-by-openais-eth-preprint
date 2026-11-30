import Paper7.WilliamsIKWValueNat

noncomputable section
namespace Paper7.WilliamsIKW.Residues
open MainUniform MainUniform.Numbers MainUniform.Labels MainUniform.SumDispatch MainUniform.SparseLogic
open NativeDfsControl NativeDfsControl.Files WilliamsTableau FiniteThreshold
theorem factor_file {α:Type} {s:α→Files.Word} {Q z:α→ℕ} {b:α→Bool}
    (pos:∀x,0<Q x) (m:N s Q) (a:N s z) (bit:Computes s (fun x=>[b x])):
    N s (fun x=>scalar (Q x) (b x) (z x)):=chooseN bit a (rem_ (minus (plus m (const s 1)) a) m pos)
theorem bitfield {α:Type} {s:α→Files.Word} (m r:α→ℕ) (j:(x:α)→Fin (m x))
    (fit:∀x,r x<2^m x) (mw:N s m) (rr:N s r) (ii:N s (fun x=>(j x).val)):
    Computes s (fun x=>[digits (m x) (r x) (j x)]):=by
  exact FilterRank.bit_ s m (fun x=>digits (m x) (r x)) j (WilliamsTableau.Fields.unary fit mw rr) ii
theorem value_file {α:Type} {s:α→Files.Word} (m Q:α→ℕ)
    (f:(x:α)→Fin (2^m x)→Bool) (z:(x:α)→Fin (m x)→ℕ)
    (has:∀x,0<m x) (big:∀x,1<Q x) (mw:N s m) (q:N s Q) (table:Computes s (fun x=>List.ofFn (f x)))
    (point:N (key s (n:=m)) (fun t=>z t.1 t.2)):
    N s (fun x=>valueN (Q x) (f x) (z x)):=by
  let l:=fun x=>2^m x
  let outer:=key s (n:=l)
  let dim:=fun t:Item l=>m t.1
  let inner:=key outer (n:=dim)
  have words:N s l:=((NativeValueOracle.Capped.totalize table).length_.computes).congr
    (fun x=>by simp only [List.length_ofFn,l])
  have address:N outer (fun t=>t.2.val):=ordinal s l
  have base:Computes outer (s∘Sigma.fst):=source s l
  have m1:N outer dim:=base.then_ (mw.reindex Sigma.fst)
  have q1:N outer (Q∘Sigma.fst):=base.then_ (q.reindex Sigma.fst)
  have fs:Computes outer (fun t=>List.ofFn (f t.1)):=base.then_ (table.reindex Sigma.fst)
  have flag:Computes outer (fun t=>[f t.1 t.2]):=
    FilterRank.bit_ outer (fun t=>2^m t.1) (fun t i=>f t.1 i) (fun t=>t.2) fs address
  have old:Computes inner (outer∘Sigma.fst):=source outer dim
  have ix:N inner (fun t=>t.2.val):=ordinal outer dim
  have mask:=bitfield (dim∘Sigma.fst) (fun t:Item dim=>t.1.2.val) (fun t=>t.2) (fun t=>t.1.2.isLt)
    (old.then_ (m1.reindex Sigma.fst)) (old.then_ (address.reindex Sigma.fst)) ix
  let drop_:=fun t:Item dim=>(⟨t.1.1,t.2⟩:Item m)
  have coord:N inner (fun t=>z t.1.1 t.2):=(old.first.both ix).then_ (point.reindex drop_)
  let vals:=fun (t:Item l) (j:Fin (dim t))=>scalar (Q t.1) (digits (m t.1) t.2.val j) (z t.1 j)
  have entry:N inner (fun t=>vals t.1 t.2):=factor_file (fun t=>(big t.1.1).le)
    (old.then_ (q1.reindex Sigma.fst)) coord mask
  have prod_:=product dim (Q∘Sigma.fst) vals (fun t=>has t.1) (fun t=>big t.1) m1 q1 entry
  have summand:=chooseN flag prod_ (const outer 0)
  exact rem_ (sumFin s l _ (fun _=>Nat.two_pow_pos _) words summand) q (fun x=>(big x).le)
end Paper7.WilliamsIKW.Residues
#print axioms Paper7.WilliamsIKW.Residues.value_file
