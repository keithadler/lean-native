mutual
inductive NTree where
  | node : List NTree → NLeaf → NTree
inductive NLeaf where
  | leaf : Array NTree → NLeaf
end
