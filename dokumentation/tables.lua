-- In a table of Markdown a bar in code is written \|, and pandoc keeps the backslash
function Table(t)
  return t:walk { Code = function(c) c.text = c.text:gsub('\\|', '|') return c end }
end
