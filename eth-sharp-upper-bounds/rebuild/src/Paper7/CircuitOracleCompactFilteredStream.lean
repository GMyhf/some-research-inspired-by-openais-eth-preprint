import Paper7.CircuitOracleCompactRewriteCells

namespace Paper7.CircuitLanguages.Relativized.Counter.MarkScan

def byteAt (B b : ℕ) (D : List (Fin w)) (xs : List Entry) (cut p : ℕ):Word:=
  if hp:p<xs.length then if cut≤p then cellBytes B b D xs[p].1 xs[p].2 (xs.drop (p+1)) else [] else []

theorem move (B b : ℕ) (D : List (Fin w)) (xs : List Entry) (e : Entry) (cut p : ℕ):
    byteAt B b D (e::xs) cut (p+1)=byteAt B b D xs (cut-1) p:=by
  have same:cut≤p+1↔cut-1≤p:=by omega
  simp only [byteAt,List.length_cons,Nat.add_lt_add_iff_right,List.getElem_cons_succ,List.drop_succ_cons,same]
theorem bare (B b : ℕ) (D : List (Fin w)) (cut p : ℕ):byteAt B b D [] cut p=[]:=by simp [byteAt]
theorem stream (B b : ℕ) (D : List (Fin w)) (N : ℕ) (xs : List Entry) (cut : ℕ) (enough:xs.length≤N):
    (List.range N).flatMap (byteAt B b D xs cut)=denseBytes B b D (xs.drop cut):=by
  induction N generalizing xs cut with
  | zero=>have eq:xs=[]:=List.length_eq_zero_iff.mp (by omega)
          subst xs;simp [denseBytes]
  | succ n ih=>
    cases xs with
    | nil=>simp [bare,denseBytes]
    | cons e xs=>
      have le:xs.length≤n:=by simp only [List.length_cons] at enough;omega
      rw [List.range_succ_eq_map,List.flatMap_cons,List.flatMap_map]
      have shift:(fun i=>byteAt B b D (e::xs) cut (i+1))=byteAt B b D xs (cut-1):=funext (move B b D xs e cut)
      change byteAt B b D (e::xs) cut 0++(List.range n).flatMap (fun i=>byteAt B b D (e::xs) cut (i+1))=_
      rw [shift,ih _ _ le]
      cases cut with
      | zero=>cases e with | mk tag v=>simp [byteAt,denseBytes]
      | succ c=>simp [byteAt]
end Paper7.CircuitLanguages.Relativized.Counter.MarkScan
#print axioms Paper7.CircuitLanguages.Relativized.Counter.MarkScan.stream

